![build](https://github.com/akhil-619/taxlean/actions/workflows/build.yml/badge.svg)

# TaxLean: India's Income-tax Act, 2025 in Lean 4

We put India's new **Income-tax Act, 2025** (as amended by the **Finance Act, 2026**) and the **Income-tax Rules, 2026** into [Lean 4](https://lean-lang.org/), a proof assistant. Then we asked it questions about how the law works, and had the answers **proved** by Lean's kernel rather than tested on a few examples: some hold for every income level (e.g. total tax never falls as income rises), others are proved exactly at the incomes stated.

**Authors:** **Pakala Akhil** ([@PakalaAkhil](https://x.com/PakalaAkhil)) and **CA Gaddam Srivarsha** ([@SriVarshaGaddam](https://x.com/SriVarshaGaddam)), over 50+ hours. Inspired by Kuber Mehta's [Leanvidhan](https://github.com/Kuberwastaken/leanvidhan).

> **Not tax advice.** This is an educational and research project, not tax, legal or accounting advice. Consult a qualified professional for your own situation. See [`SOURCES.md`](SOURCES.md).

## Key results

All amounts are tax year 2026-27, after 4% cess and ₹10 rounding. "Income" means total (taxable) income, after deductions such as the standard deduction.

**When earning more costs more than you earn** ([`TaxLean/Theorems.lean`](TaxLean/Theorems.lean))
- Total tax **never falls** as income rises, for every taxpayer category: proved for all incomes.
- Old regime, resident below 60: **₹0** at ₹5,00,000 and **₹13,000** at ₹5,00,010 (no marginal relief on the s.156(1) rebate).
- New regime, ₹12L to ₹12.7L: each extra ₹1 earned costs **₹1.04** (marginal relief + 4% cess). The same happens just above the ₹50L, ₹1cr and ₹2cr surcharge thresholds (and ₹5cr in the old regime).

**Old vs new regime** ([`TaxLean/RegimeTable.lean`](TaxLean/RegimeTable.lean))
- The old regime only costs less once extra deductions (80C, HRA, home-loan interest, …) reach **₹4.87L** at ₹13L income, **₹7.08L** at ₹20L, and **≈₹7.75L for most incomes from ₹24L to ₹5 crore**, then rising (≈₹59L at ₹6cr). It is *not* flat: just above the new regime's ₹50L, ₹1cr and ₹2cr surcharge thresholds it dips, to as low as ₹3.77L (at ₹53.77L), ₹3.67L (at ₹1.0367cr) and ₹2.67L (at ₹2.0268cr), because the new regime crosses into a higher surcharge tier before the old regime's lower income does. Each listed figure is proved to be the exact minimum (`table_correct`, `breakEven_dips`).

**Equity capital gains and the ₹12L rebate** ([`TaxLean/CapitalGains.lean`](TaxLean/CapitalGains.lean))
- ₹12L salary → ₹0, but ₹10L salary + ₹2L short-term equity gains → **₹41,600**.
- ₹12L salary + ₹60,000–₹1,25,000 long-term equity gains → **₹62,400**, even though the gains themselves are below the ₹1.25L threshold.
- An unclear phrase in s.156(2)(b) is worth **₹31,200**: ₹52,000 or ₹83,200 depending on how it is read.

**Cross-references: 4 citation slips** ([`reports/cross_reference_audit.md`](reports/cross_reference_audit.md), [`reports/work3_results.md`](reports/work3_results.md))
- Checked: 3,742 internal references in the Act (to clause level, 8,191 provisions), 2,497 website links, 443 table-row references, and 1,539 references in the Rules.
- Four citation slips, all confirmed in the Gazette text. None changes anyone's tax.

| # | Where | Written | Should be |
|---|---|---|---|
| F1 | Act s.36(9) | section 32(1)(h) | section 32(h) (s.32 has no sub-sections) |
| F2 | Act s.71(2) | section 70(zd) or (zf) | section 70(1)(zd) or (zf) |
| F3 | Act s.71(3) | section 70(ze) | section 70(1)(ze) |
| R1 | Rule 189A(1)(g), G.S.R. 961(E) | section 337(1) [Table: Sl. No. 2] | section 337 (Table: Sl. No. 2) (s.337 has no sub-sections) |

Plus one website-only issue: Schedule II, item 17 is hyperlinked to s.10 of the 2025 Act instead of s.10(15) of the 1961 Act.

## Check it yourself

Every claim above is a Lean theorem. `lake build` re-checks all of them, and `tools/audit.sh` confirms no `sorry`, no `native_decide`, and only Lean's three standard axioms. GitHub runs both on every push (badge above). Build steps are below.

---

## Technical overview

## What this project models

The engine computes tax on an **already-determined total income** (after deductions/exemptions) for ordinary slab-rate income of an **individual**. It does not compute total income itself.

Six individual categories are covered:

| Regime | Category | Description |
|---|---|---|
| New (s.202(1)) | `.newResident` | Resident individual |
| New (s.202(1)) | `.newNonResident` | Non-resident individual (no s.156 rebate) |
| Old (First Schedule Part I-B) | `.oldResidentBelow60` | Resident individual below 60 (basic exemption ₹2.5L) |
| Old | `.oldResidentSenior` | Resident individual aged 60 to <80 (exemption ₹3L) |
| Old | `.oldResidentSuperSenior` | Resident individual aged ≥80 (exemption ₹5L) |
| Old | `.oldNonResident` | Non-resident individual (basic exemption ₹2.5L; no rebate) |

For each category the model applies the relevant slabs, rebate under s.156, surcharge with marginal relief, 4% Health and Education Cess, and final rounding to the nearest ₹10 under s.516.

### Out of scope

- Special-rate incomes in the main engine (`Model.lean`). Equity capital gains under ss.196 and 198 are covered separately in `TaxLean/CapitalGains.lean`, for new-regime residents with income up to ₹50L; winnings (s.194) and other special rates are not modelled.
- Agricultural income.
- HUF, AOP/BOI, artificial juridical persons, firms, companies, co-operatives, local authorities and other non-individual assessees.
- Computation of total income, deductions, exemptions, TDS/advance tax, interest, penalties or refunds.

---

## Status

### Track A — complete (2026-12-17)

- `TaxLean/Model.lean`: all definitions (categories, slab functions, rebate, surcharge, cess, rounding, final tax).
- `TaxLean/Proofs.lean`: slab bounds and monotonicity; explicit `taxAfterRebate` formulas for all six categories; `taxAfterRebate_mono`.
- `TaxLean/Surcharge.lean`: piecewise `grossTax` formulas for all categories/bands; uncapped boundary inequalities.
- `TaxLean/Monotone.lean`: gross tax, cess, rounding and final tax are non-decreasing in income for every category.
- `TaxLean/Theorems.lean`: headline results (table below).

Verification: full `lake build` succeeds (only harmless `if_pos`/`if_neg` deprecation warnings). `tools/audit.sh` confirms no `sorry`, no `native_decide`, and only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. Concrete-value theorems are checked by the Lean kernel with `decide`.

### What the model shows: earning more can cost more than the extra income

All proved in `TaxLean/Theorems.lean` (amounts in rupees, after 4% cess and ₹10 rounding). Total income is itself rounded to the nearest ₹10 (s.516), so the first income above ₹5L is ₹5,00,010 (`cliff_at_5L_after_rounding`):

| Where | Income change | Tax change | Why |
|---|---|---|---|
| Old regime, resident below 60 | ₹5,00,000 → ₹5,00,010 | ₹0 → ₹13,000 | s.156(1) rebate stops at ₹5L with no marginal relief |
| Old regime, resident 60–80 | ₹5,00,000 → ₹5,00,010 | ₹0 → ₹10,400 | same |
| Old regime, resident 80+ | ₹5,00,000 → ₹5,00,010 | ₹0 → ₹0 | no cliff: basic exemption is already ₹5L |
| New regime, resident | ₹12,00,000 → ₹12,70,000 | ₹0 → ₹72,800 | s.156(2)(b) marginal relief equals the extra income; 4% cess is added on top, so each extra rupee costs ₹1.04 |
| New regime, resident | ₹50L → ₹50.1L | +₹10,400 | surcharge marginal relief + cess |
| New regime, resident | ₹1cr → ₹1.01cr | +₹1,04,000 | same |
| New regime, resident | ₹2cr → ₹2.01cr | +₹1,04,000 | same (new regime's last threshold: surcharge stops at 25%) |
| Old regime, resident below 60 | ₹5cr → ₹5.01cr | +₹1,04,000 | same (37% band, old regime only) |

These are consequences of the encoded readings in `SOURCES.md`, not a claim that the law is wrong; the ₹5L old-regime cliff and the cess-on-marginal-relief effect are known to practitioners, and here they are machine-checked.

### Track B — cross-reference audit of the whole Act

Source: the Income Tax Department's official consolidated text of the Income-tax Act, 2025 as amended by the Finance Act, 2026 (553 sections and schedules, with the site's own hyperlinks). The Act is broken into **8,191 provisions** ([`data/provisions.json`](data/provisions.json)) and every cross-reference, linked or plain text, is resolved against that tree ([`tools/xref/`](tools/xref)).

| Check | Result |
|---|---|
| 2,497 hyperlinks: target exists and matches the link text | 0 broken, 0 mismatched |
| Clause-level targets ("section 515(3)(b)") | all exist except 3 |
| References to provisions omitted by FA 2026 | none in live text |
| Plain-text references ("sub-section (2)", "clause (b) of sub-section (1)") | 3,742 resolved |

**Lean:** [`TaxLean/Act/Resolve.lean`](TaxLean/Act/Resolve.lean) proves, kernel-checked, that all 3,742 resolved references point to provisions that exist, and that the 3 below point to provisions that don't.

**Findings** (wording confirmed in the Gazette of India, No. 35, 21 Aug 2025):

| # | Where | Written | Should be |
|---|---|---|---|
| F1 | s.36(9) | section 32(1)(h) | section 32(h) (s.32 has no sub-sections) |
| F2 | s.71(2) | section 70(zd) or (zf) | section 70(1)(zd) or (zf) |
| F3 | s.71(3) | section 70(ze) | section 70(1)(ze) |
| F4 | Sch. II, Sl. 17 | link on "section 10(15)…of the Income-tax Act, 1961" | website links to s.10 of the 2025 Act; text is fine |

These are citation slips whose intended target is clear from context; they are reported as such, not as errors in the law's substance. Full report and caveats: [`reports/cross_reference_audit.md`](reports/cross_reference_audit.md).

The earlier heuristic prototype ([`tools/act_struct.py`](tools/act_struct.py), [`data/act_structure.json`](data/act_structure.json), [`reports/whole_act_audit.md`](reports/whole_act_audit.md)) parsed the PDF text at section level; it is kept for reference but superseded by the above.

### Theorem table

| Result | Status | Meaning |
|---|---|---|
| `slabTax_mono` | Proved | Slab tax before rebate is non-decreasing in income for every category. |
| `taxAfterRebate_newResident` | Proved | New-regime resident rebate: zero up to ₹12L; above ₹12L tax is capped at income minus ₹12L. |
| `taxAfterRebate_newNonResident` | Proved | New-regime non-resident gets no rebate. |
| `taxAfterRebate_oldResidentBelow60/Senior/SuperSenior` | Proved | Old-regime resident categories: zero up to ₹5L; otherwise slab tax. |
| `taxAfterRebate_oldNonResident` | Proved | Old-regime non-resident gets no rebate; slab tax applies. |
| `taxAfterRebate_eq_slabTax_of_gt_50L` | Proved | Above ₹50L rebate is zero, so tax after rebate equals slab tax. |
| `taxAfterRebate_mono` | Proved | Tax after rebate is non-decreasing for every category. |
| `piece10/15/25/37_mono` | Proved | Surcharge-included pieces are non-decreasing where surcharge is capped by marginal relief. |
| `grossTax_newResident_piece10/15/25` | Proved | Exact piecewise gross tax for new-regime residents in each surcharge band. |
| `grossTax_old*_piece10/15/25/37` | Proved | Exact piecewise gross tax for every old-regime category in each surcharge band. |
| `grossTax_mono_above` | Proved | Gross tax (tax + surcharge) is non-decreasing above ₹50L for every category. |
| `grossTax_mono` | Proved | Gross tax is non-decreasing at every income level, every category. |
| `tax_monotone` | Proved | **Final tax payable (after cess and ₹10 rounding) never decreases when income increases**, every category. |
| `cess_four_percent`, `total_is_tax_plus_cess` | Proved | Cess is 4% of tax plus surcharge; total is their sum. |
| `zero_tax_newResident_upto_12L` | Proved | New-regime resident pays zero tax up to ₹12L. |
| `zero_tax_oldResident*_upto_5L` | Proved | Old-regime residents (all three age bands) pay zero tax up to ₹5L. |
| `nonResident_no_rebate_at_12L` | Proved | At ₹12L, new-regime resident pays ₹0, non-resident ₹62,400. |
| `cliff_at_5L_after_rounding`, `oldResidentBelow60_above_5L` | Proved | ₹0 at ₹5,00,000; ₹13,000 at ₹5,00,010 (the first income above ₹5L after s.516 rounding), and at least ₹13,000 for every higher income. |
| `cliff_oldResidentSenior_at_5L`, `oldResidentSenior_above_5L` | Proved | Same cliff for 60–80: ₹0 → ₹10,400. |
| `no_cliff_oldResidentSuperSenior_at_5L` | Proved | No cliff for 80+. |
| `newResident_marginal_relief_zone` | Proved | For ₹12L < income ≤ ₹12.7L, income-tax equals exactly the income above ₹12L. |
| `newResident_pays_104_percent_of_excess` | Proved | In that zone, tax before rounding is 104% of the income above ₹12L. |
| `newResident_surcharge_50L`, `newResident_surcharge_1cr`, `newResident_surcharge_2cr`, `oldResidentBelow60_surcharge_5cr` | Proved | At surcharge thresholds, extra income costs 104% in tax. |
| `TaxLean.Act.every_reference_resolves` | Proved | Every resolved cross-reference in the Act points to a provision that exists (3,742 references, 8,191 provisions). |
| `TaxLean.Act.known_broken_are_broken` | Proved | The references in findings F1–F3 point to provisions that do not exist. |
| `TaxLean.Act.intended_targets_exist` | Proved | Their evident intended targets 32(h), 70(1)(zd/ze/zf) do exist. |
| `TaxLean.Act.counts` | Proved | 8,191 provisions, 3,742 references, 3 findings (4 references), 7 named parser gaps. |

---

### Work_3: regime break-even, capital gains, table and Rules references

Full results: `reports/work3_results.md`.

- `TaxLean/Regime.lean`, `TaxLean/RegimeTable.lean`: exact old-vs-new regime break-even deductions, proved minimal for 51 incomes x 3 age groups (`table_correct`, `isBreakEven_spec`). Resident below 60: ₹4.87L at ₹13L income; ≈₹7.75L for most incomes from ₹24L to ₹5cr, dipping to ₹2.67–3.77L just above the ₹50L/₹1cr/₹2cr surcharge thresholds; rising above that (≈₹59L at ₹6cr, ≈₹94L at ₹10cr).
- `TaxLean/CapitalGains.lean` (ss.196, 198, 156): ₹10L salary + ₹2L STCG pays ₹41,600 (`twelve_lakh_with_stcg`); ₹12L salary + ₹60k-₹1.25L LTCG pays ₹62,400 for every amount in that range (`taxfree_ltcg_costs_62400`); the unclear phrase in s.156(2)(b) is worth ₹31,200 (`reading_matters`).
- `tools/work3/table_refs.py`: 613 table-row references (Act + Rules), sub-section-aware; 0 broken in the Act.
- `tools/work3/rules_refs.py`: Income-tax Rules, 2026 (341 items from incometaxindia.gov.in) checked against the Act. 1,116 section/clause references, 170 table-row references and 253 rule-to-rule references. One candidate slip, **R1**: Rule 189A cites "section 337(1)", but s.337 has no sub-sections; confirmed in the Gazette text, G.S.R. 961(E), 30-10-2026 (`reports/work3_findings.csv`).

## Build

Lean toolchain: `leanprover/lean4:v4.37.0` (see `lean-toolchain`). No Mathlib.

On Windows PowerShell:

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
cd taxlean   # the cloned repository folder
lake build
```

Fast single-file check (does not replace `lake build`):

```powershell
lake env lean TaxLean/Surcharge.lean
```

The final project expects `lake build` to pass with no `sorry`.

---

## Repository layout

| Path | Purpose |
|---|---|
| `TaxLean/Model.lean` | Definitions: categories, slabs, rebates, surcharge, cess, rounding, final tax. |
| `TaxLean/Proofs.lean` | Slab/rebate lemmas and `taxAfterRebate` monotonicity. |
| `TaxLean/Surcharge.lean` | Surcharge/gross-tax piecewise formulas and monotonicity above ₹50L. |
| `TaxLean/Monotone.lean` | Full monotonicity: gross tax, cess, rounding, final tax. |
| `TaxLean/Theorems.lean` | Headline theorems (table above). |
| `TaxLean.lean` | Library root importing all modules. |
| `tools/audit.sh` | Trust audit: build, forbid `sorry`/`native_decide`, print axioms of headline theorems. |
| `TaxLean/Act/Data.lean` | Generated: provision IDs and resolved references, per section (do not edit by hand). |
| `TaxLean/Act/Resolve.lean` | Cross-reference theorems (Track B). |
| `tools/xref/` | Cross-reference pipeline (Python): links, provision tree, checks, Lean generator. |
| `data/provisions.json` | Provision tree of the whole Act (8,191 provisions). |
| `data/reference_edges.json` | Every checked reference with its resolution. |
| `reports/cross_reference_audit.md`, `reports/findings.csv` | Cross-reference report and findings. |
| `SOURCES.md` | Legal citations (gazette-verified), model assumptions, proved-vs-read labels and disclaimer. |
| `STATUS.md` | Concise done / pending / next-task checklist for both tracks. |
| `tools/act_struct.py` | Heuristic whole-Act structural extractor (Python stdlib). |
| `data/act_structure.json` | Generated structural dataset: sections, schedules, chapters, candidate refs, FA amendments. |
| `reports/whole_act_audit.md` | Generated whole-Act structural audit report with caveats. |
| `statutes/` | Not included: download statute texts from the official URLs in `SOURCES.md`. |
| `LICENSE` | Apache License 2.0. |

---

## Method and honesty notes

- The Act's percentage rates are encoded in **micro-rupees** (`rupee = 1_000_000`), so `x%` is exact integer arithmetic. The only division-based operation is final rounding to a multiple of ₹10.
- The model assumes input income is total income after deductions/exemptions and already rounded to ₹10 as required under s.516; it then rounds the final amount payable.
- Surcharge is computed on income-tax after rebate. Above the surcharge thresholds, rebates are zero, so proofs work with slab tax there.
- **Proved in Lean** means the arithmetic consequences of the encoded formulas are machine-checked. It does not by itself establish that a particular legal reading is the only possible interpretation, nor replace legal advice.
- Old-regime slabs, surcharge, marginal relief and 4% cess have been checked against the enacted Finance Act 2026 gazette PDF (`statutes/finance-act-2026-gazette.pdf`). See [`SOURCES.md`](SOURCES.md) for exact citations and local line references.
- Track B is a structural check of citations only, not a legal interpretation. The Lean proof covers the parsed data; parser correctness is backed by the checks and manual review described in the report, not by Lean.

---

## Disclaimer

**Not tax advice.** This repository is for education, formal-methods research and public technical demonstration only. It creates no client or advisory relationship. For any actual tax matter, consult the enacted statute, official gazette/notifications and a qualified tax professional.
