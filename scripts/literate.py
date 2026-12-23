#!/usr/bin/env python3
"""The Agda code of a source file, for the scripts that scan sources.

A `.agda` file is all code.  In a literate Markdown file (`.lagda.md`) only the fenced blocks opened by ``` or
```agda are code (as for Agda itself, also inside HTML comments); every other line is prose.  `read` blanks the prose
lines, so line numbers are kept and a `?` or the word `postulate` in a sentence is not seen.

Usage: literate.py FILE...   (prints the code of each file, for use with grep)"""
import re
import sys

EXTS = (".lagda.md", ".agda")
FENCE = re.compile(r"^\s*```\s*([\w-]*)\s*$")


def is_source(path):
    return path.endswith(EXTS)


def stem(path):
    """`path` without its source extension."""
    for ext in EXTS:
        if path.endswith(ext):
            return path[: -len(ext)]
    return path


def code(path, text):
    if not path.endswith(".lagda.md"):
        return text
    out, lang = [], None  # lang: the language of the open fence, None outside fences
    for line in text.split("\n"):
        m = FENCE.match(line)
        if lang is None:
            lang = m.group(1) if m else None
            out.append("")
        elif m and not m.group(1):
            lang = None
            out.append("")
        else:
            out.append(line if lang in ("", "agda") else "")
    return "\n".join(out)


def read(path):
    with open(path, encoding="utf-8") as f:
        return code(path, f.read())


if __name__ == "__main__":
    for p in sys.argv[1:]:
        print(read(p))
