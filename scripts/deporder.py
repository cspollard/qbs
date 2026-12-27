#!/usr/bin/env python3
"""Print source files, leaves of the import graph first (one per line), so that checking them in this order
builds one module per Agda process, which keeps each process under the heap cap (`RAMLIMIT` in the Makefile).

  scripts/deporder.py SRC...              every module of the source directories
  scripts/deporder.py --for DIR SRC...    the modules of DIR, and of SRC... those that they import
"""
import os, re, sys

import literate

args = sys.argv[1:]
want = None
if args[:1] == ['--for']:
    want, args = args[1], [args[1]] + args[2:]

files, roots = {}, []
for src in args:
    for d, _, fs in sorted(os.walk(src)):
        for f in sorted(fs):
            if literate.is_source(f):
                p = os.path.join(d, f)
                m = literate.stem(os.path.relpath(p, src)).replace('/', '.')
                files.setdefault(m, p)
                if want in (None, src):
                    roots.append(m)

imp = re.compile(r'^\s*(?:open\s+)?import\s+([^\s;()]+)', re.M)
done = set()


def visit(m):
    if m in done or m not in files:
        return
    done.add(m)
    for x in imp.findall(literate.read(files[m])):
        visit(x)
    print(files[m])


sys.setrecursionlimit(10000)
for m in sorted(roots):
    visit(m)
