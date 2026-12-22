"""Check the named claims against the article, target list and printed declarations."""
from graphlib import TopologicalSorter
import json
import re
from pathlib import Path

here = Path(__file__).resolve().parent
tex = (here.parent / "directions.tex").read_text(encoding="utf-8")
statements = (here / "report/statements.txt").read_text(encoding="utf-8")
names = (here / "targets.txt").read_text(encoding="utf-8").splitlines()
claims = json.loads((here / "claims.json").read_text(encoding="utf-8"))
keys = {c["key"] for c in claims}

if len(keys) != len(claims) or len(keys) != 20 or len(names) != len(set(names)) or len(names) != 40:
    raise ValueError("Unexpected inventory or duplicate entries")

if len({c["quote"] for c in claims}) != len(keys):
    raise ValueError("Duplicate excerpt")
for c in claims:
    name = c["declaration"]
    if (name not in names or not re.fullmatch(r"[a-z][a-z0-9_]*", c["key"])
            or not re.search(r"^" + re.escape(name) + r"(?=[ \n]|\.\{)", statements, re.M)):
        raise ValueError(name)
    if not c["quote"] or tex.count(c["quote"]) != 1 or not c["statement"] or not c["assumptions"]:
        raise ValueError(c["key"])
    if not set(c["dependencies"]) <= keys or c["key"] in c["dependencies"]:
        raise ValueError(c["dependencies"])
    for ref in c["background"]:
        if "\\bibitem{" + ref + "}" not in tex:
            raise ValueError(ref)
if len({c["declaration"] for c in claims}) != len(keys):
    raise ValueError("Duplicate declaration")
tuple(TopologicalSorter({c["key"]: c["dependencies"] for c in claims}).static_order())
print(f"Linked {len(keys)} claims to excerpts and checked the list of {len(names)} targets.")
