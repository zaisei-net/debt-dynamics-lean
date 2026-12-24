# Changelog

All notable changes to this project are recorded in this file.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [0.1.3] - 2026-12-24

Documentation only. The Lean statements and proofs are unchanged from 0.1.2.

### Fixed

- Corrected the novelty statement in the READMEs again. T1var_pv_identity, and the equivalence of transversality and
  the budget constraint in T2var_tfae, are already proved in other files of the LeanEconomics organization
  (`gb_iterate`, `wealth_pv_identity`, `varDisc_tendsto_zero_iff`, `pv_discount_iff`). Version 0.1.2 described them as
  specific to this repository, because the search relied on the names used in RvsG.lean. For a time-varying `a`, what
  remains specific is the part on boundedness.

### Added

- A section on other LeanEconomics files in `docs/prior-work-correspondence.md` and `docs/先行研究との対応.md`.

## [0.1.2] - 2026-12-20

Documentation only. The Lean statements and proofs are unchanged from 0.1.1.

### Fixed

- Corrected the novelty statement in the READMEs. `Cochrane/FiscalConstraints/FiscalConstraints/RvsG.lean`
  in LeanEconomics/MonetaryEconomics (Robert Kirkby, public since 2026-10-20) already proves the results of this
  repository for constant `a` (T2, T3, T4) in discrete time, and much more. It was overlooked when this
  repository was published. What remains specific here is listed in the READMEs; none of it is new mathematics.

### Added

- LeanEconomics/MonetaryEconomics in the related work of both READMEs.
- `docs/prior-work-correspondence.md` and `docs/先行研究との対応.md`: theorem-by-theorem correspondence with RvsG.lean.

## [0.1.1] - 2026-12-20

Documentation only. The Lean statements and proofs are unchanged from 0.1.0.

### Added

- README (English and Japanese): a section "How this was made" describing the division of work
  between the author and an AI agent (Claude Code), and stating that the work has not been
  reviewed by a human expert.
- README: sections on the assumptions of the model, future work (empirical work and extensions),
  and building; full bibliography in the Japanese README.
- `CHANGELOG.md`.

### Changed

- README: rewritten section by section (Japanese) and translated to match (English). The theorem
  table now gives statements as formulas, with the economic meaning in a separate subsection.
- README: "Related work" updated after a renewed search on 2026-12-19.
  - Corrected: geometrikz/econlib covers both micro- and macroeconomics, but not government
    debt-ratio dynamics.
  - Added: MathEconLib, formal-applied-math/formal-mathfin (a structurally similar equivalence
    for firm valuation), marcodelpin/tollens, and both projects named EconCSLib.
  - Removed: "EconLib4", which is not a Lean project.
  - The novelty statement now refers to the 2026-12-19 search.
- README, docstrings and blueprint: the name "interest-growth factor" (Japanese "利子・成長比"),
  which is not standard terminology, is replaced by a description of `a = (1 + r) / (1 + g)`.
- Docstrings: Japanese explanations rewritten as full sentences; the module docstring of
  `DebtDynamics.MainTheorems` reordered to the Mathlib headings (Main statements, Notation,
  Implementation notes, References, Tags).

## [0.1.0] - 2026-12-01

First release.
