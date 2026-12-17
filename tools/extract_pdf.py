"""Extract plain text from the downloaded statute PDFs (page breaks as form-feed)."""
import sys
from pathlib import Path

import pypdf

base = Path(__file__).resolve().parent.parent / "statutes"
jobs = [
    ("fa-2026-service-public.pdf", "act-2025-as-amended-by-fa-2026.txt"),
    ("income-tax-act-2025-egazette.pdf", "act-2025-egazette.txt"),
]
for src, dst in jobs:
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
