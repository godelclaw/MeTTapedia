import Lake

open System Lake DSL

package Mettapedia where
  version := v!"0.1.0"

require "leanprover-community" / mathlib @ git "85e3a25e006c35636f0e53b0e9296caca2685bc0"

-- Editable local repos live in ../externals.
require ordered_semigroups from "../externals/ordered_semigroups"

require Foundation from "../externals/Foundation"

require exchangeability from "../externals/exchangeability"

require provenance from "../externals/provenance"

require borel_det from "Mettapedia/SetTheory/BorelDeterminacy"

require catLogic from "Mettapedia/CategoricalLogic"

require Metatheory from "../externals/Metatheory"

require MettaHyperonFull from "../externals/LeaTTa"

require algorithms from "../algorithms"

require mettail_core from "../batteries/mettail-core"

require gf_core from "../batteries/gf-core"

require certifyingDatalog from "../externals/certifyingDatalog"

require «mm-lean4» from "../standalone/mm-lean4"

-- Editable declarative Lean-core source used by the GSLT environment-growth bridge.
require lean4lean from "../externals/lean4lean"

-- Standalone Knuth–Skilling external (canonical home; namespace `KnuthSkilling.*`).
-- Replaces the previously embedded copy at `Mettapedia/ProbabilityTheory/KnuthSkilling/`.
require «ks-foundations-of-inference-lean» from "../standalone/ks-foundations-of-inference"

-- Navier–Stokes lane dependencies, pinned. The reviewed Lean 4.34 compatibility
-- patches are replayed by `../navier-stokes/scripts/prepare-upstreams.sh`.
require NavierStokesAndEuler from git
  "https://github.com/openai/NavierStokesAndEuler.git" @
  "f9e8bc5b38b6e212696e8a30e3e91517af887bbd"

require EulerBlowup from git
  "https://github.com/tristanbuckmaster/fluid_lean.git" @
  "d0124689230b58b4f86e7b90ac59de06404b3b6b" / "euler-blowup"

require CKN from git
  "https://github.com/scottnarmstrong/CaffarelliKohnNirenberg.git" @
  "381d658ead0f03a18361965cc0427ce3fa5844ab"

require CIVAxisymmetric from git
  "https://github.com/scottnarmstrong/CIVAxisymmetric.git" @
  "9f539dc7bf7ddd414d3ef81df539e1bef229f681"

@[default_target] lean_lib Mettapedia

/-- The Four-Colour lane is a declared target so that it has a build gate of
its own.  It is deliberately not part of `Mettapedia`'s default closure: the
lane is large, and forcing it into every build would make ordinary work on the
rest of the library expensive.  Build it by name. -/
lean_lib FourColorLane where
  roots := #[`Mettapedia.GraphTheory.FourColor]

/-- The Navier–Stokes lane, built in this one project. Its sources stay in
`../navier-stokes`; like the Four-Colour lane it is built by name. -/
lean_lib MettapediaNS where
  srcDir := "../navier-stokes"
  roots := #[`MettapediaNS]

lean_exe mettapedia where root := `Main

lean_exe metamathNIKAudit where
  root := `Mettapedia.Languages.Metamath.DatabaseNIKAudit

lean_exe checkRFC8259NativeForestExact where
  root := `Mettapedia.GSLT.Tools.CheckRFC8259NativeForestExact
