"""Extract text from a PDF passed on the command line: python extract_any.py <pdf> <out.txt>"""
import sys
from pathlib import Path

import pypdf

base = Path(__file__).resolve().parent.parent / "statutes"
src, dst = sys.argv[1], sys.argv[2]
reader = pypdf.PdfReader(str(base / src))
pages = []
for i, page in enumerate(reader.pages):
    try:
        pages.append(page.extract_text() or "")
    except Exception as exc:  # noqa: BLE001
        pages.append(f"[[EXTRACT ERROR page {i + 1}: {exc}]]")
text = "\n\f\n".join(pages)
(base / dst).write_text(text, encoding="utf-8")
print(f"{src}: {len(reader.pages)} pages -> {dst} ({len(text)} chars)")
