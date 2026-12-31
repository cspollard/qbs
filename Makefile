# Typecheck the qbs library (src/QBS).
#   make               same as `make check`
#   make check         strict: every module must produce no Agda output (so no unsolved holes `?`),
#                      and there are no postulates.
#   make check-reals   the same for reals/, the modules that use agda-reals (scripts/check-reals.sh; library
#                      reals/qbs-reals.agda-lib).  Needs `git submodule update --init lib/agda-reals`.
#   make progress     unsolved holes are tolerated (skeleton modules live at their final paths, with
#                      `--safe` in their headers).  Agda forbids --allow-unsolved-metas together with --safe,
#                      so this checks an overlay copy of src/ in _build/progress (scripts/progress-overlay.py:
#                      files with holes get --allow-unsolved-metas, their importers lose --safe).  Any other
#                      error or a postulate still fails; files with holes are listed with their counts
#                      (scripts/holes.py counts the `?` and `{! !}` holes, since Agda prints nothing for them).
#   make html          generate build/Everything.agda (imports every module) and the Agda HTML documentation in
#                      html/.  It builds from the root, reusing the interfaces of `make check` (and leaving them for it),
#                      unless some file has holes: then from the progress overlay, so that skeleton modules are
#                      included.  The literate module src/QBS/Index.lagda.md, the landing page, is rendered with pandoc (required; PANDOC=...)
#                      and scripts/index.css to html/index.html (also html/QBS.Index.html, the target of the Agda
#                      links); html/Everything.html lists every module.  Does not serve.  Used by the Pages workflow
#                      (.github/workflows/pages.yml), which publishes html/.
#   make htmlserve     `make html`, then serve html/ with python's http.server on 0.0.0.0:$(PORT) (default 8081).
#   make serve         only serve the existing html/ (no build).
#   make longcheck     flag unwieldy declarations (scripts/longdecls.py: > 18 lines, 1000 characters or 130 columns);
#                      known offenders are listed in scripts/longdecls.baseline, anything new fails.  Needs no Agda.
#   make doccheck      check the docs against the code (scripts/doccheck.py): every module has a header comment,
#                      docs/Modules.md is current (regenerate with scripts/modindex.py), docs/Interface.md names exist,
#                      verbatim excerpts in docs/*.md are still in the sources.  Needs no Agda.
#   make clean         delete the Agda interfaces (_build/) and the logs, for a from-scratch check.
#   make profile       typecheck from scratch with `--profile=modules` (one mode per run in Agda 2.7) and write
#                      per-module/per-definition timings to profile/ (see TODO.md, "Compile time").
#   make profile-tree  cold pass in dependency order (leaves first), each module limited to LIMIT=120 s;
#                      slow modules are killed and their dependents skipped (JOBS=N for parallel levels).
#   make profile-MODULE as above for one module, e.g. `make profile-QBS.Analysis.Riesz`; the
#                      interfaces of its dependencies are reused.
#   make -j N ...      runs N modules at once.  Modules whose interfaces are missing are checked by
#                      their dependents' agda runs too, so run `make all-interfaces` once first if
#                      parallel runs race on a cold _build.
# Every Agda process is limited to 2 GB of heap (RAMLIMIT).  The modules are checked leaves of the import graph
# first (scripts/deporder.py), so that a cold run builds one module per process.
# Needs Agda 2.7.0.1 with the libraries `standard-library` (v2.3) and `agda-categories`
# (v0.3.0, 02be9337) registered in ~/.agda/libraries (qbs.agda-lib depends on them).
# Agda finds qbs.agda-lib in this directory.

AGDA    ?= agda
# No Agda process may use more than 2 GB of heap.  Every call to agda below passes the limit, and -c: the compacting
# collector needs no second copy of the live data, which the modules that load most of the library have no room for.
RAMLIMIT ?= 2G
AGDA_RTS := +RTS -M$(RAMLIMIT) -c -RTS
HOLES   ?= scripts/holes.py
PROGDIR := _build/progress
SRC     := src
LOGDIR  := _build/logs
PROFDIR := profile
FILES   := $(sort $(shell find $(SRC) -name '*.agda' -o -name '*.lagda.md'))
MODULES := $(patsubst $(SRC)/%.lagda.md,%,$(FILES:$(SRC)/%.agda=%))
# leaves of the import graph first: a cold run then builds one module per process
ORDERED := $(shell python3 $(dir $(HOLES))deporder.py $(SRC))
LOGS    := $(patsubst $(SRC)/%.lagda.md,$(LOGDIR)/%.log,$(ORDERED:$(SRC)/%.agda=$(LOGDIR)/%.log))
# the landing page of the HTML docs: a literate module, rendered by pandoc to html/index.html
INDEX   := QBS.Index
PANDOC  ?= pandoc
LITERATE = $(dir $(HOLES))literate.py

.PHONY: longcheck doccheck import-check check check-reals progress html htmlserve serve report clean all-interfaces profile profile-tree
.DELETE_ON_ERROR:

# `check` is strict.  `progress` prepares the overlay and runs the same report inside it.
longcheck:
	@python3 scripts/longdecls.py --check --top 0 >/dev/null

doccheck:
	@python3 scripts/doccheck.py

import-check:
	@python3 scripts/unused-imports.py --check
check:
	@$(MAKE) --no-print-directory report MODE=strict
check-reals:
	@AGDA="$(AGDA)" AGDA_RTS="$(AGDA_RTS)" sh scripts/check-reals.sh
progress:
	@python3 scripts/progress-overlay.py $(SRC) $(PROGDIR)
	@$(MAKE) --no-print-directory -C $(PROGDIR) -f $(CURDIR)/Makefile report MODE=progress SRC=src HOLES=$(CURDIR)/scripts/holes.py

PORT ?= 8081
# Where html builds: the root, sharing _build/ with `check`, unless a file has holes.
HTMLDIR = $(if $(shell python3 $(HOLES) $(FILES)),$(PROGDIR),.)
html:
	@command -v $(PANDOC) >/dev/null || { echo "make html: pandoc not found (it renders $(INDEX) to html/index.html); install it or set PANDOC=..." >&2; exit 1; }
	@if [ $(HTMLDIR) != . ]; then python3 scripts/progress-overlay.py $(SRC) $(PROGDIR); fi
	@mkdir -p build html
	@{ echo '{-# OPTIONS --without-K #-}'; echo 'module Everything where'; \
	   for m in $(MODULES); do echo "import $$(echo $$m | tr / .)"; done; } > build/Everything.agda
	@if [ $(HTMLDIR) != . ]; then mkdir -p $(PROGDIR)/build && cp build/Everything.agda $(PROGDIR)/build/; fi
	@cd $(HTMLDIR) && for f in $$(python3 $(CURDIR)/scripts/deporder.py src); do $(AGDA) $(AGDA_RTS) $$f >/dev/null || exit 1; done
	@cd $(HTMLDIR) && $(AGDA) $(AGDA_RTS) -i build --html --html-highlight=auto --html-dir=$(CURDIR)/html build/Everything.agda
	@mv html/$(INDEX).md build/$(INDEX).md
	@$(PANDOC) --standalone -f markdown -t html5 --metadata pagetitle="Quasi-Borel spaces in Agda" \
	  --css Agda.css --css index.css -o html/$(INDEX).html build/$(INDEX).md
	@cp scripts/index.css html/index.css
	@cp html/$(INDEX).html html/index.html
htmlserve: html
	@$(MAKE) --no-print-directory serve
serve:
	@echo "serving html/ at http://$$(ipconfig getifaddr en0 2>/dev/null || hostname):$(PORT)/"
	@cd html && python3 -m http.server $(PORT) --bind 0.0.0.0

# One log per module: the Agda output minus the "Checking" lines.  Any source change re-runs every
# module (Agda itself reuses unchanged interfaces, so this is cheap).
define check-module
@mkdir -p $(dir $@)
@echo "agda $<"
@$(AGDA) $(AGDA_RTS) $< 2>&1 | grep -v Checking > $@ || true
endef

$(LOGDIR)/%.log: $(SRC)/%.agda $(FILES)
	$(check-module)

$(LOGDIR)/%.log: $(SRC)/%.lagda.md $(FILES)
	$(check-module)

all-interfaces:
	@for f in $(ORDERED); do $(AGDA) $(AGDA_RTS) $$f >/dev/null 2>&1 || true; done

# Read the logs and apply the strict/progress policy.
report: $(LOGS)
	@fails=0; holes=0; \
	for f in $(FILES); do \
	  log=$(LOGDIR)/$${f#$(SRC)/}; log=$${log%.agda}; log=$${log%.lagda.md}.log; \
	  if [ "$(MODE)" = progress ]; then \
	    n=$$(python3 $(HOLES) $$f | awk '{print $$2}'); \
	    if [ -n "$$n" ]; then echo "holes: $$f ($$n)"; holes=$$((holes + n)); fi; \
	  fi; \
	  [ -s $$log ] || continue; \
	  echo "== $$f"; head -8 $$log; fails=$$((fails + 1)); \
	done; \
	if [ "$(MODE)" = progress ]; then bad='postulate'; else bad='postulate|\{!'; fi; \
	found=0; \
	if grep -rlE "$$bad" $(SRC) --include='*.agda'; then found=1; fi; \
	for f in $(filter %.lagda.md,$(FILES)); do \
	  if python3 $(LITERATE) $$f | grep -qE "$$bad"; then echo $$f; found=1; fi; \
	done; \
	if [ $$found -eq 1 ]; then echo "postulate or hole found"; fails=$$((fails + 1)); fi; \
	echo "files: $(words $(FILES)), holes: $$holes, failures: $$fails"; \
	[ $$fails -eq 0 ]

clean:
	rm -rf _build $(PROFDIR)

# Profiling.  Agda 2.7 allows one --profile mode at a time (modules | definitions | internal).
# `make profile` is the cold per-module baseline (mode `modules`, plus `+RTS -s` GC/memory totals);
# `make profile-QBS.X.Y` re-checks one module (its interface is deleted first, dependencies are
# reused) once per mode and writes profile/QBS/X/Y.{modules,definitions,internal}.txt.
PROFMODES := modules definitions internal

# Dependency-ordered, time-limited pass: every module individually, leaves of the import graph first,
# killed after LIMIT seconds (then SLOW; its dependents are skipped).  Resumable; see the script.
LIMIT ?= 120
profile-tree:
	python3 scripts/profile-tree.py --limit $(LIMIT) --agda $(AGDA) --heap $(RAMLIMIT) --out $(PROFDIR) --jobs $(or $(JOBS),1)

profile: clean
	@mkdir -p $(PROFDIR)
	@for f in $(ORDERED); do \
	  m=$${f#$(SRC)/}; m=$${m%.agda}; m=$${m%.lagda.md}; mkdir -p $(PROFDIR)/$$(dirname $$m); \
	  echo "profile $$m"; \
	  /usr/bin/time -p $(AGDA) --profile=modules $$f +RTS -M$(RAMLIMIT) -c -s -RTS \
	    > $(PROFDIR)/$$m.modules.txt 2>&1 || echo "FAILED: $$m"; \
	done
	@echo "slowest first: grep -H '^real' -r $(PROFDIR) | sort -k2 -n -r | head"

profile-%:
	@p=$$(echo '$*' | tr . /); mkdir -p $(PROFDIR)/$$(dirname $$p); \
	f=$(SRC)/$$p.agda; [ -f $$f ] || f=$(SRC)/$$p.lagda.md; \
	for mode in $(PROFMODES); do \
	  find _build -path "*/$$p.agdai" -delete; \
	  echo "== $$mode"; \
	  /usr/bin/time -p $(AGDA) --profile=$$mode $$f +RTS -M$(RAMLIMIT) -c -s -RTS 2>&1 \
	    | tee $(PROFDIR)/$$p.$$mode.txt; \
	done
