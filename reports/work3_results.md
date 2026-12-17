# Work_3 results (17 Dec 2026)

Lean results are machine-checked (`tools/audit.sh`: no `sorry`/`native_decide`, standard axioms only). Reference-check findings were machine-flagged; R1 has since been confirmed against the Gazette text (see below). Not tax advice.

## #5 Old vs new regime break-even (`TaxLean/Regime.lean`, `TaxLean/RegimeTable.lean`)

How much in extra deductions/exemptions (80C, HRA, home-loan interest, the standard-deduction difference, …) a resident needs before the old regime costs no more than the new one. "Income" here means total income under the new regime.

| Income | Below 60 | 60–80 | 80+ |
|---|---|---|---|
| ₹13L | ₹4,87,476 | ₹4,74,976 | ₹4,24,976 |
| ₹15L | ₹5,37,476 | ₹5,24,976 | ₹4,83,318 |
| ₹20L | ₹7,08,318 | ₹6,99,984 | ₹6,66,651 |
| ₹24L to ₹5cr, except the bands below | **₹7,74,984–₹7,74,988** | ₹7,66,651–₹7,66,654 | ₹7,33,318–₹7,33,321 |
| Dip just above ₹50L (₹50.03L–₹59.63L), lowest at ₹53.77L | **₹3,77,273** | ₹3,74,582 | ₹3,64,582 |
| Dip just above ₹1cr (₹1.0003cr–₹1.0982cr), lowest at ₹1.0367cr | **₹3,67,394** | ₹3,64,380 | ₹3,53,380 |
| Dip just above ₹2cr (₹2.0003cr–₹2.1697cr), lowest at ₹2.0268cr | **₹2,67,371** | ₹2,64,496 | ₹2,52,996 |
| ₹6cr | **₹59,07,836** | ₹58,99,502 | ₹58,66,169 |
| ₹8cr | ₹76,59,660 | ₹76,51,327 | ₹76,17,994 |
| ₹10cr | **₹94,11,485** | ₹94,03,152 | ₹93,69,818 |

- `table_correct`: for all 51 incomes × 3 age groups, the old regime is no worse at that amount and strictly worse with ₹1 less.
- `isBreakEven_spec`: that makes it the exact minimum (any smaller deduction loses).
- Dips: just above the new regime's surcharge thresholds, the new regime crosses into a higher surcharge tier before the old regime (lower income after deductions) does, so the break-even falls. The bands and lowest points come from a ₹1,000-step scan (`tools/work3/breakeven_scan.lean`); the three lowest points are proved in `breakEven_dips`. The scan itself is an `#eval`, not a proof.
- Above ₹5cr the old regime's 37% surcharge band applies while the new regime's surcharge stops at 25% (from ₹2cr), so the break-even keeps rising (still ₹7.75L at ₹5.01cr because of marginal relief, then ₹59L at ₹6cr, ₹94L at ₹10cr).
- The ₹12L zero-tax point means the new regime is never worse up to ₹12L (`new_regime_free_upto_12L`).

## #6 Equity capital gains under the new regime (`TaxLean/CapitalGains.lean`)

Sources: s.196 (short-term, 20%), s.198 (long-term, 12.5% above ₹1,25,000), s.156(2)-(3) (rebate capped at tax "as per the rates provided in section 202(1)"). Scope: salary/ordinary income ≥ ₹4L, total ≤ ₹50L.

- `twelve_lakh_with_stcg`: ₹12L salary → ₹0. ₹10L salary + ₹2L short-term equity gains (same total) → **₹41,600**.
- `taxfree_ltcg_costs_62400`: ₹12L salary + long-term equity gains anywhere from ₹60,000 to ₹1,25,000 → **₹62,400**. The gains themselves are below the ₹1.25L threshold (taxed at ₹0), but they push total income over ₹12L and the rebate runs out. Proved for every amount in the range.
- `reading_matters`: s.156(2)(b) compares "the income-tax payable on such total income" with income above ₹12L. If that phrase includes the tax on capital gains, ₹11L salary + ₹1.5L STCG pays ₹52,000; if not, ₹83,200. **The text doesn't settle which: a ₹31,200 ambiguity.**
- `cg_agrees_with_engine`: with no gains, this module matches the main engine at 461 incomes.

## #7 Table-row references and TDS rates (`Work_3/table_refs.py`)

- Every reference to a table row ("Table: Sl. No. X(y)") across the Act and the Rules: **613 checked** (429 from sections, 14 from Schedules, 170 from the Rules), each matched to the table in the right sub-section (s.393 has 5 tables in sub-sections (1)–(5)).
- From the Act itself: 0 broken.
- TDS rates for non-residents' special-rate income (s.393(2) Table, Sl. Nos. 11–16) equal the rates in the charging sections 208, 209 and 210.
- Planted test errors (wrong row and wrong sub-item numbers) were all caught.

## #1 Income-tax Rules, 2026 → Act (`Work_3/rules_refs.py`)

Source: 341 items (Rules 1–333 + 189A, 281A–D, 288A + Appendices I–II) from the official site, saved as `statutes/it-rules-2026.json`.

- 1,116 references from the Rules to sections/clauses of the Act, resolved against Work_2's provision tree (`data/provisions.json`: 8,277 entries, including table and note nodes; the Lean proof uses 8,191 provision IDs): 1,100 resolve; the 16 flags were reviewed (14 references to other Acts or table layouts that the parser misread, 1 parser nesting issue (Rule 48 → s.146(5)(a)(ii)(B) exists), 1 real).
- 170 table-row references from the Rules: 1 real flag (same one).
- 253 references between rules: all point to existing rules.

### Candidate finding

**R1. Rule 189A cites "section 337(1) [Table: Sl. No. 2]", but s.337 has no sub-sections.** It is one paragraph plus a Table, in both the website text and the gazette-based PDF. The Act itself cites the same row correctly as "section 337 (Table: Sl. No. 2)" (s.445). Same type of slip as Work_2's F1 ("32(1)(h)" for "32(h)").

**Status:** Confirmed 17 Dec 2026 against the Gazette text of Notification No. 139/2026, G.S.R. 961(E), 30 Oct 2026 (Income-tax (Eighth Amendment) Rules, 2026), Rule 189A(1)(g): "as referred to in section 337(1) [Table: Sl. No. 2]". Read from a copy of the Gazette PDF hosted by a2ztaxcorp.net; cite the egazette.gov.in copy when publishing.

## #3 Stale references to the 1961 Act in other laws: paused

- General Clauses Act, 1897, s.8 reads references to a repealed-and-re-enacted Act as references to the new one, so such references are outdated rather than broken.
- India Code's new site blocked the search route.
- Revisit only if a clean corpus of central Acts becomes available.
