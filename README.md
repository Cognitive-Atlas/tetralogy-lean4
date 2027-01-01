# Tetralogy Lean 4 Verification Suite — Zero-Mathlib Core (`E1` & `E2`, Release `v1.1`)

Machine-checked Lean 4 (`leanprover/lean4:v4.36.0-rc2`) verification suite accompanying the **Foundation Programme (`E1-I..VI`, 6 articles)** and **Emergence Programme (`E2-0..V, VII..XIV`, 14 articles)** by Fabien Déchery ([ORCID 0009-0004-3609-4683](https://orcid.org/0009-0004-3609-4683), Cognitive Atlas).

> **Companion Repositories:**
> - **Preprint Archive (`CC BY-NC-ND 4.0`):** [**`Cognitive-Atlas/tetralogy-papers`**](https://github.com/Cognitive-Atlas/tetralogy-papers) (all `21` core PDFs + `Programme_Overview_E1_E2.pdf` + generic HAL links)
> - **Tier B Mathlib Companion (`MIT`):** [**`Cognitive-Atlas/yang-mills-mass-gap-lean4`**](https://github.com/Cognitive-Atlas/yang-mills-mass-gap-lean4) (`E2-VI-A`, `61` active Mathlib modules, `142` `#print axioms`, `11` explicitly isolated custom axioms, `0 sorry`)
> - **Open Nuclear Dataset & Solvers (`MIT`):** [**`Cognitive-Atlas/nuclear-soliton-chart`**](https://github.com/Cognitive-Atlas/nuclear-soliton-chart) (`706`-ee + `140`-odd `BTIR_280 v4`)

**License:** All Lean 4 code in this repository is licensed under **MIT**; companion manuscripts remain under **CC BY-NC-ND 4.0** (aligned with HAL).

---

## Single Machine Truth Table (`E1 + E2` Core — `21/21` Articles, `0 sorry`, `0 native_decide`)

| Repository | Scope (`Articles`) | `.lean` Files | Non-Blank Lines | `pub thm` | `priv thm` | `lem` | Total `thm+lem` | `#print axioms` | Custom Axioms | Status |
|:---|:---|---:|---:|---:|---:|---:|---:|---:|:---:|:---|
| **`E1_Foundations/`** | `E1-I..VI` (`6`) | `43` | `4,691` | `153` | `18` | `0` | **`171`** | **`153`** | `0` | `0` Mathlib; `6/6` standalone + `program/` bridges |
| **`E2_Emergence/`** | `E2-0..V, VII..XIV` (`14`) | `86` | `9,509` | `462` | `119` | `0` | **`581`** | **`306`** | `0` | `0` Mathlib; `14/14` standalone + `Bridge_E1_to_E2` + `Bridge_E2XIII_to_E2XIV` |
| **Subtotal Tier A (This Repo)** | **`20/21` articles** | **`129`** | **`14,200`** | **`615`** | **`137`** | **`0`** | **`752`** | **`459`** | **`0`** | **100% Zero-Mathlib (`python3 verify_all.py`)** |
| *Tier B Companion (`yang-mills-mass-gap-lean4`)* | `E2-VI-A` (`1`, Mathlib) | `61` | `11,689` | `209` | `19` | `4` | **`232`** | **`142`** | `11` *(isolated)* | Single frozen canonical source (`0` fork) |
| **TOTAL (`E1 + E2` Core)** | **`21/21` articles** | **`190`** | **`25,889`** | **`824`** | **`156`** | **`4`** | **`984`** | **`601`** | **`11`** *(Tier B only)* | **`0 sorry` / `0 native_decide`** |

---

## Design Principles

1. **100% Standalone Zero-Mathlib Article Packages (`articles/`):** Every article package compiles completely on its own with **zero Mathlib**, **zero external dependencies**, **zero shared `CoreInterfaces/`**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and **zero compiler warnings**.
2. **Typed Programme & Inter-Programme Bridges (`program/`):** Programme layers import untouched standalone packages via Lake `[[require]]` (including `Bridge_E1_to_E2` and `Bridge_E2XIII_to_E2XIV`, proving exact element-wise equality of the 16 SM hypercharges between `E2-XIII` and `E2-XIV`).
3. **Zero Numerical Bluff & Explicit Open Frontiers:** Numerical PDE, FEM, Hartree–Fock, and RG calculations are never smuggled in as Lean `axiom`s. Lean 4 certifies exact algebraic, rational-interval, spectral, combinatorial, and topological theorems, paired with anti-vacuity negative controls (`CheckNegative.lean`) and explicit zero-axiom inventories of open boundaries (`OpenFrontiers.lean`).
4. **Forthcoming Releases:** Constructive Yang–Mills mass-gap companions and downstream programmes will be released via tagged versions upon archival deposit.

## Quick Verification

```bash
python3 verify_all.py
```
