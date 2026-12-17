# SOURCES — TaxLean legal basis and proved-vs-read labels

**This project is not tax advice.** It is a formal/computational model of selected provisions. Always consult the enacted statute, official gazette and a qualified tax professional for real tax positions.

Project: `tax-lean` — Lean 4 formalization of Indian individual income-tax computation for **tax year 2026-27 (FY 2026-27)**.
Last reviewed: 2026-12-17.

---

## 1. Statutes and official documents

| Document | Status / what it is | Local file | Source |
|---|---|---|---|
| **Income-tax Act, 2025** (Act 30 of 2025), as amended by the Finance Act, 2026 | Consolidation text in force from 1 April 2026; used for sections 156, 202 and 516 | `statutes/act-2025-as-amended-by-fa-2026.txt` (extracted from `statutes/fa-2026-service-public.pdf`, 686 pp.) | Income Tax Department compilation of the Income-tax Act, 2025 as amended by Finance Act, 2026 (PDF copy stored in `statutes/`) |
| **Finance Act, 2026** (Act No. 4 of 2026) | **Enacted Act**, assented 30 March 2026, published in the Gazette of India; used to verify First Schedule Part I-B slabs, surcharge, marginal relief and 4% cess | `statutes/finance-act-2026-gazette.pdf` (121 pp.) and extracted `statutes/finance-act-2026-gazette.txt` | Gazette of India: <https://egazette.gov.in/WriteReadData/2026/271439.pdf>; official Income Tax Department copy: <https://incometaxindia.gov.in/documents/d/guest/finance-act-2026-pdf-1> |
| **Finance Bill, 2026** (Bill No. 3 of 2026, as introduced in Lok Sabha on 1 February 2026) | Bill text; kept for drafting history / cross-check only | `statutes/finance-bill-2026.txt` (extracted from `statutes/finance-bill-2026.txt` / local Budget PDF) | <https://www.indiabudget.gov.in/doc/Finance_Bill.pdf> |
| Finance Bill 2026 — Memorandum | Official explanatory memorandum, useful cross-check for policy/rates | not separately stored | <https://www.indiabudget.gov.in/doc/memo.pdf> |

### Verification note (updated 2026-12-17)

- The enacted **Finance Act, 2026 (No. 4 of 2026)** gazette PDF was downloaded from `egazette.gov.in` and checked directly on 2026-12-17.
- **Verified in the enacted gazette text:**
  - First Schedule, Part I-B, Paragraph A old-regime slabs for all three individual age/exemption categories (gazette text lines 5814–5935);
  - Part I-B, Paragraph F, Table 1 individual surcharge rates 10%/15%/25%/37% and Table 2 marginal-relief thresholds/formula `Wn = Un + Vn` (lines 5996–6055 and 6112–6138);
  - section 3(4)(b) Table Sl. No. 10 new-regime individual surcharge rates 10%/15%/25% (no 37%) and section 3(5) marginal-relief formula `Tn = Rn + Sn` with thresholds 50L→1cr, 1cr→2cr, 2cr→none (lines 923–985 and 1020–1066);
  - section 3(15) Health and Education Cess at 4% of income-tax plus applicable surcharge (lines 2193–2200);
  - section 3(1) charging tax year 2026-27 at Part I-B rates (lines 622–627).
- The earlier `statutes/finance-act-2026-indiabudget.pdf` is actually a 232-page copy of the **Finance Bill as introduced** (Bill No. 3 of 2026), not the enacted Act. The final rates were therefore checked against the gazette PDF above, not that Budget file.
- The consolidated Act text used for s.156, s.202 and s.516 is the Income Tax Department compilation “[AS AMENDED BY FINANCE ACT, 2026]”; its extraction has minor encoding artifacts in headings, but the operative section text was readable and cross-checked.
- **Not tax advice.**

---

## 2. Exact legal readings encoded in `TaxLean/Model.lean`

| Model element | Legal reading encoded | Primary citation (enacted law) | Where checked locally |
|---|---|---|---|
| Tax year / rates | Tax year 2026-27; new-regime rates in s.202(1); old-regime rates in Part I-B of First Schedule | Income-tax Act, 2025, s.202(1); Finance Act, 2026, s.3(1) and First Schedule Part I-B, Paragraph A | `act-2025-as-amended-by-fa-2026.txt` lines 11782–11804; `finance-act-2026-gazette.txt` lines 622–627, 5814–5935 |
| New-regime slabs | Up to ₹4L nil; ₹4L–8L 5%; ₹8L–12L 10%; ₹12L–16L 15%; ₹16L–20L 20%; ₹20L–24L 25%; above ₹24L 30% | Income-tax Act, 2025, s.202(1) Table | `act-2025-as-amended-by-fa-2026.txt` lines 11795–11804 |
| Old-regime slabs — general individual (below 60), HUF/AOP etc. | Exemption ₹2.5L; ₹2.5L–5L 5%; ₹5L–10L 20%; above ₹10L 30% | Finance Act, 2026, First Schedule Part I-B, Paragraph A(I) | `finance-act-2026-gazette.txt` lines 5814–5840 |
| Old-regime slabs — resident individual age 60 to <80 | Exemption ₹3L; ₹3L–5L 5%; ₹5L–10L 20%; above ₹10L 30% | Finance Act, 2026, First Schedule Part I-B, Paragraph A(II) | `finance-act-2026-gazette.txt` lines 5896–5918 |
| Old-regime slabs — resident individual age ≥80 | Exemption ₹5L; ₹5L–10L 20%; above ₹10L 30% | Finance Act, 2026, First Schedule Part I-B, Paragraph A(III) | `finance-act-2026-gazette.txt` lines 5919–5935 |
| Rebate — resident individual, old regime / general s.156(1) | Resident individual with total income ≤₹5L: lower of 100% of income-tax or ₹12,500 | Income-tax Act, 2025, s.156(1) | `act-2025-as-amended-by-fa-2026.txt` lines 9677–9682 |
| Rebate — resident individual under new regime s.156(2) | If income ≤₹12L: lower of 100% of tax or ₹60,000. If income >₹12L and tax exceeds excess over ₹12L: deduct the excess. Deduction capped at tax under s.202(1) rates (s.156(3)) | Income-tax Act, 2025, s.156(2)–(3) | `act-2025-as-amended-by-fa-2026.txt` lines 9683–9695 |
| No rebate for non-residents | s.156(1) and s.156(2) are limited to a resident individual; model sets rebate to zero for `.newNonResident` and `.oldNonResident` | Income-tax Act, 2025, s.156(1)–(2) (text “resident in India” / “resident individual”) | `act-2025-as-amended-by-fa-2026.txt` lines 9678, 9683 |
| New-regime surcharge | 10% where income >₹50L up to ₹1cr; 15% >₹1cr up to ₹2cr; 25% >₹2cr; no 37% slab for new regime | Finance Act, 2026, s.3(4)(b) Table Sl. No.10 and s.3(5) | `finance-act-2026-gazette.txt` lines 923–985, 1020–1066 |
| Old-regime surcharge | 10% >₹50L–₹1cr; 15% >₹1cr–₹2cr; 25% >₹2cr–₹5cr; 37% >₹5cr | Finance Act, 2026, First Schedule Part I-B, Paragraph F, Table 1, Sl. No.1.B | `finance-act-2026-gazette.txt` lines 5996–6055 |
| Marginal relief — old regime | Total income-tax+surcharge shall not exceed tax+surcharge at threshold plus income above threshold; formula `Wn = Un + Vn`; thresholds 50L→1cr, 1cr→2cr, 2cr→5cr, 5cr→none | Finance Act, 2026, First Schedule Part I-B, Paragraph F, Table 2 | `finance-act-2026-gazette.txt` lines 6112–6138 |
| Marginal relief — new regime | Tax+surcharge shall not exceed tax+surcharge at threshold plus income above threshold; formula `Tn = Rn + Sn`; thresholds 50L→1cr, 1cr→2cr, 2cr→none | Finance Act, 2026, s.3(5) and Table thereunder | `finance-act-2026-gazette.txt` lines 1020–1066 |
| Health and Education Cess | 4% of income-tax as increased by applicable surcharge | Finance Act, 2026, s.3(15) | `finance-act-2026-gazette.txt` lines 2193–2200 |
| Rounding | Total income or amount payable/refundable rounded to nearest ₹10, ignoring paise; last figure 5 or more rounds up | Income-tax Act, 2025, s.516 | `act-2025-as-amended-by-fa-2026.txt` lines 26593–26603 |

### Related amendments checked (context, not directly used in the slab engine)

- s.202(2)(a)(iii) (reference to s.144) omitted by Finance Act, 2026 w.e.f. 1 April 2026 — `act-2025-as-amended-by-fa-2026.txt` lines 11811, 11828–11830.
- s.195(1) rate changed from 60% to 30% — Finance Act, 2026, s.55 (gazette line 3248) and consolidated Act; not part of this model.
- Finance Act, 2026 (Act No. 4 of 2026) received assent on 30 March 2026 and is published in the Gazette of India; `finance-act-2026-gazette.txt` lines 1–17.

---

## 3. Model simplifications / scope assumptions (hand-selected, not proved legal conclusions)

These are modelling choices, not claims that the Act is limited to them:

- Taxpayer is an **individual**; only six categories are modelled:
  `.newResident`, `.newNonResident`, `.oldResidentBelow60`, `.oldResidentSenior` (60–<80), `.oldResidentSuperSenior` (≥80), `.oldNonResident`.
- Model input `i` is **total income after all deductions/exemptions**, expressed in whole rupees, and assumed already rounded to the nearest ₹10 as required for total income under s.516. The engine applies s.516 rounding to the final amount payable.
- Only **ordinary slab-rate income** is modelled. Special-rate incomes (e.g. capital gains under ss.196–198, winnings under s.194, other special rates) are out of scope.
- **Agricultural income** is out of scope.
- HUF, AOP/BOI, artificial juridical persons, firms, companies, co-operatives, local authorities and other assessees are out of scope for this engine.
- Surcharge is computed on **income-tax after rebate**. For incomes above ₹50L, rebates are zero, so the model/proofs treat tax after rebate as slab tax there.
- Money is represented in **micro-rupees** (`rupee = 1_000_000`) so percentages are exact integer arithmetic; the final amount is rounded to the nearest ₹10. **This unit representation is a computational device, not a legal rule.**
- The model does not compute total income, deductions, exemptions, TDS/advance tax, interest, penalties or refunds; it computes tax on an already-determined total income.

---

## 4. Proved in Lean vs read from law (honest status)

### Machine-checked in Lean (as of 2026-12-17)

- Arithmetic definitions in `TaxLean/Model.lean` type-check.
- `TaxLean/Proofs.lean` (built earlier; compiles):
  - `Mono`, `band_mono`
  - slab upper bounds: `newSlabTax_le_12L`, `oldSlabTax_le_5L`, `newSlabTax_le_excess_above_50L`
  - slab monotonicity: `newSlabTax_mono`, `oldSlabTax_mono`, `slabTax_mono`
  - exact simplified formulas for `taxAfterRebate` in all six categories:
    `taxAfterRebate_newResident`, `taxAfterRebate_newNonResident`,
    `taxAfterRebate_oldResidentBelow60`, `taxAfterRebate_oldResidentSenior`,
    `taxAfterRebate_oldResidentSuperSenior`, `taxAfterRebate_oldNonResident`
  - `taxAfterRebate_eq_slabTax_of_gt_50L`
  - `taxAfterRebate_mono` for every category
- `TaxLean/Surcharge.lean` (**built successfully with `lake build TaxLean.Surcharge`** on 2026-12-17):
  - monotonicity helpers `min_mono`, `offset_mono`, `piece10_mono`, `piece15_mono`, `piece25_mono`, `piece37_mono`;
  - uncapped boundary inequalities `new_uncapped_10M`, `new_uncapped_20M`, `old_uncapped_10M`, `old_uncapped_20M`, `old_uncapped_50M`;
  - piecewise formulas for `grossTax` in every category and surcharge band:
    - new resident and new non-resident: `grossTax_*_piece10/15/25`;
    - old categories: `grossTax_oldResidentBelow60_*`, `grossTax_oldResidentSenior_*`, `grossTax_oldResidentSuperSenior_*`, `grossTax_oldNonResident_*` for `piece10/15/25/37`;
  - `mono_of_step`, boundary equalities `new_piece10_eq_piece15`, `new_piece15_eq_piece25`, and monotonicity of `grossTax` above ₹50L for `.newResident` and `.newNonResident`.
- No `sorry` or `native_decide` occurs in `TaxLean/*.lean`; full `lake build` succeeds (2026-12-17).

**What “proved in Lean” means here:** the arithmetic consequences of the encoded model are machine-checked (for example, if tax is computed by these formulas, monotonicity/rebate/surcharge identities follow). It does **not** prove that the encoded legal reading is the only possible interpretation of the Act. The legal rates/thresholds themselves are hand-encoded from the cited statute/gazette and are not proved from first principles.

### Completed 2026-12-17

- `TaxLean/Monotone.lean`: monotonicity of `grossTax` above ₹50L for all categories (`grossTax_mono_above`); `grossTax_mono`, `roundToTenRupees_mono`, `taxPayable_mono`, `taxRupees_mono` for every category and income level.
- `TaxLean/Theorems.lean`: `tax_monotone`; `cess_four_percent`; zero tax up to ₹12L (new resident) and ₹5L (old residents); `nonResident_no_rebate_at_12L`; old-regime ₹5L cliff theorems; `newResident_marginal_relief_zone` and `newResident_pays_104_percent_of_excess`; 104% at surcharge thresholds.
- Full `lake build` passes; `tools/audit.sh` confirms no `sorry`/`native_decide` and only standard axioms.

Not yet attempted: `tax_le_income`.

---

## 5. Whole-Act structural prototype (Track B, non-Lean, not proved in Lean)

`tools/act_struct.py` performs a **heuristic structural scan** of:

- `statutes/act-2025-as-amended-by-fa-2026.txt` — source for the 536 sections, 16 schedules, chapter headings, and candidate cross-references;
- `statutes/finance-act-2026-gazette.txt` — source for Finance Act 2026 Part B (Income-tax Act, 2025 amendments, sections 35–129).

Outputs: `data/act_structure.json` and `reports/whole_act_audit.md` (generated 2026-12-17).

Status labels:
- **Parsed/structured (candidate):** section count 536, schedules 16, chapters 23, sub-chapter labels 40, FA 2026 amendment clauses 95, candidate section edges 2,082 (3,054 occurrences).
- **Known extraction artifacts (not Act errors):** s.207 line begins `5207.` (page digit merged); 4+ digit sequences from merged footnote superscripts (e.g. `section 6717`); prior-law footnote text can leak references into candidate counts.
- **Not proved in Lean and not legal interpretation:** the structural graph and audit report are a prototype dataset for later Lean encoding and consistency checks. Manual verification and footnote-aware parsing are pending.

**Not tax advice.** See §5 disclaimer.

---

### 5.1 Cross-reference audit source (Track B, 2026-12-17)

- **Text:** Income-tax Act, 2025 as amended by the Finance Act, 2026, from the Income Tax Department's site (https://www.incometaxindia.gov.in/income-tax-act-2025), obtained via the same search service the page uses to list the Act (act "Income-tax Act, 2025", year 2026): 553 items with full HTML, hyperlinks and footnotes. Not redistributed in this repository.
- **Integrity checks:** 553/553 items; sections 1–536 + 354A, none missing or duplicated; Schedules I–XVI; every item tagged Income-tax Act, 2025 / 2026; all 164 footnote markers resolve; 549/553 items match the PDF consolidation on random 8-word samples (≥70%); the 4 lower matches (s.288, s.354, Sch. IV, Sch. VI) are amended provisions or PDF extraction artefacts.
- **Findings confirmed against:** Income-tax Act, 2025, Gazette of India Extraordinary, Part II Sec. 1, No. 35, 21 Aug 2025 (pp. 63, 117, 502).
- **Status label:** the reference graph is parsed data; `TaxLean/Act/Resolve.lean` proves properties of that data, not of the parser.

## 6. Disclaimer

**This repository and its documentation are for education, research and formal-methods demonstration only. They are not tax, legal, accounting or financial advice. No client relationship is created. Tax law and interpretation may change; verify against the enacted Finance Act 2026 and official Income-tax Act, 2025 text before relying on any computation.**
