# Cross-reference pipeline

Python 3 + BeautifulSoup/lxml. Input: the site's JSON export of the Act (553 items with HTML), not included in this repository (see `SOURCES.md` §5).

```bash
ACT=statutes/it-act-2025-as-amended-fa2026.json
python3 tools/xref/links.py      $ACT out/                         # (a)/(b): every hyperlink -> out/linked_refs.csv
python3 tools/xref/provisions.py $ACT data/provisions.json         # provision tree (step 1)
python3 tools/xref/sanity.py     data/provisions.json              # numbering breaks in the tree
python3 tools/xref/ctx.py        $ACT out/linkctx.json             # text around each link
python3 tools/xref/check_c.py    $ACT out/linkctx.json data/provisions.json out/check_c.csv   # (c) clause-level
python3 tools/xref/check_e.py    $ACT data/provisions.json out/check_e.csv                    # (e) plain text; also writes out/check_e_edges.json
python3 tools/xref/gen_lean.py   data/provisions.json out/check_e_edges.json TaxLean/Act      # Lean data
bash tools/audit.sh                                                                          # build + proof audit
```

`data/reference_edges.json` in this repository is the `check_e_edges.json` used to generate `TaxLean/Act/Data.lean`.
