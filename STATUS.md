# STATUS — TaxLean

Last updated: 2026-12-17

**Two tracks now:**
- **Track A — computation engine (Lean): complete** for individual slab-rate income, tax year 2026-27. Full build + audit pass.
- **Track B — whole-Act cross-reference audit: first release done (2026-12-17).** Broader structural formalisation continues: Lean encoding of Income-tax Act 2025 + Finance Act 2026, amendment/cross-reference graph, consistency checks, public status site. Structural/audit formalisation only — not a proof of legal meaning.

## Done

### Track A — computation engine

- [x] Scope and six individual categories defined in `TaxLean/Model.lean`.
- [x] New-regime slabs (s.202), old-regime slabs (First Schedule Part I-B), rebates (s.156), surcharges with marginal relief, 4% cess and s.516 rounding encoded.
- [x] `TaxLean/Proofs.lean`: slab/rebate bounds, exact `taxAfterRebate` formulas for all six categories, `taxAfterRebate_mono`.
- [x] `TaxLean/Surcharge.lean`: piecewise `grossTax` formulas for all categories/bands, boundary inequalities, monotonicity above ₹50L for new-regime categories. Builds with `lake build TaxLean.Surcharge`.
- [x] Legal citations verified against the enacted Finance Act 2026 gazette (Act No. 4 of 2026) and consolidated Income-tax Act, 2025; recorded in `SOURCES.md`.
- [x] Drafted `README.md`, `SOURCES.md`; not-tax-advice disclaimer included.
- [x] Git repository initialized (`.lake/`, `statutes/` ignored); initial commit `8b82782`.

### Track B — whole-Act structural prototype (non-Lean)

- [x] `tools/act_struct.py`: heuristic parser for Act 2025 + Finance Act 2026 gazette.
- [x] Parsed coverage: 536 Act sections (none missing), 16 schedules, 23 chapters, 40 sub-chapter labels, FA 2026 Part B ss.35–129 = 95 amendment clauses.
- [x] Candidate section cross-reference graph: 2,082 distinct edges / 3,054 occurrences; 61 old-1961-Act-context refs skipped; 1 candidate unresolved ref (known parse artifact).
- [x] Generated `data/act_structure.json` and `reports/whole_act_audit.md`.
- [x] Recorded extraction artifacts: s.207 appears as `5207.` (page-digit merge); ≥6 merged footnote superscripts like `section 6717`; prior-law footnotes may leak refs.

## Done — Track A completion (2026-12-17, Claude)

- [x] `TaxLean/Monotone.lean`: old-regime monotonicity above ₹50L; `grossTax_mono`, `roundToTenRupees_mono`, `taxPayable_mono`, `taxRupees_mono` for all six categories.
- [x] `TaxLean/Theorems.lean`: `tax_monotone`; cess identity; zero tax up to ₹12L (new resident) and ₹5L (old residents); non-resident no rebate; old-regime ₹5L cliff (₹0 → ₹13,000 / ₹10,400 at ₹5,00,010; none for 80+); 104% marginal-rate zone ₹12L–₹12.7L; 104% at surcharge thresholds (₹50L, ₹1cr, ₹5cr).
- [x] `TaxLean.lean` imports all modules; full `lake build` passes.
- [x] `tools/audit.sh`: no `sorry`/`native_decide`; only standard axioms.
- [x] `Model.lean` comments now cite the enacted Finance Act 2026 (were citing the Bill).
- [ ] Optional: `tax_le_income`; clean `if_pos`/`if_neg` deprecation warnings.
- [x] Scratch files removed from the published repository.

## Done — Track B cross-reference audit (2026-12-17)

- [x] Source: official site's consolidated Act (553 items, HTML + footnotes); integrity checks in `SOURCES.md` §5.
- [x] All 2,497 hyperlinks: target exists, matches link text.
- [x] Provision tree: 8,191 provisions (`tools/xref/provisions.py`, `data/provisions.json`).
- [x] Clause-level, omitted-target and plain-text reference checks (`tools/xref/check_c.py`, `check_e.py`).
- [x] Lean: `TaxLean/Act/Resolve.lean` (`every_reference_resolves`, `known_broken_are_broken`); audit passes.
- [x] Findings F1–F4 confirmed in gazette text; report `reports/cross_reference_audit.md`.

## Pending — Track B (whole-Act structural)

- [ ] Chapter references ("Chapter XIX-B") into the Lean proof.
- [ ] Schedule table rows ("Sl. No.") as provisions; check references to them.
- [ ] Re-run after each Finance Act and publish the diff.

- [ ] Harden `tools/act_struct.py`: merged footnote superscripts, prior-law footnote isolation, FA target/operation parsing; regenerate JSON + report.
- [ ] Manually review unresolved/outlier references and chapter refs (XXVIII, XXXVII).
- [ ] Parse FA 2026 s.3 rates and Schedules as amendment context; verify all amendment targets exist; track inserted/substituted/omitted sections.
- [ ] Generate Lean structural module from JSON (section/schedule/amendment records + edge list) and prove structural invariants.
- [ ] Build static public status site (`docs/index.html`) from JSON; optional GitHub Pages.
- [ ] Later: expand computable slices (capital gains/special rates etc.) one at a time.

## Pending — docs / release

- [x] `README.md` / `STATUS.md` updated with final theorem table; full build recorded.
- [ ] Commit Track B prototype on a clean working tree; decide GitHub visibility and publish; optionally add CI build workflow.

## Known caveats

- Model input is total income after deductions/exemptions on ordinary slab-rate income, assumed already rounded to ₹10 under s.516; only the final amount is rounded by the engine.
- “Proved in Lean” covers arithmetic consequences of the encoded model, not uniqueness of the legal interpretation.
- Track B code is heuristic structural extraction, not a legal reading; counts are candidate counts until footnote-aware parsing and manual review are done.
- **Not tax advice.** See `SOURCES.md`.

## Key files

- `README.md` — project overview and theorem table.
- `SOURCES.md` — legal citations and proved-vs-read labels.
- `STATUS.md` — this checklist.
- `TaxLean/Model.lean`, `TaxLean/Proofs.lean`, `TaxLean/Surcharge.lean` — Lean modules.
- `tools/act_struct.py` — whole-Act structural extractor.
- `data/act_structure.json` — generated structural dataset.
- `reports/whole_act_audit.md` — generated audit report.


## Work_3

- [x] Regime break-even (`Regime.lean`, `RegimeTable.lean`).
- [x] Equity capital gains + s.156 rebate (`CapitalGains.lean`).
- [x] Table-row references (Act + Rules); TDS non-resident rates vs charging sections.
- [x] Income-tax Rules, 2026 to Act reference check: one candidate (R1).
- [x] R1 confirmed in Gazette text: G.S.R. 961(E), 30-10-2026, Rule 189A(1)(g).
