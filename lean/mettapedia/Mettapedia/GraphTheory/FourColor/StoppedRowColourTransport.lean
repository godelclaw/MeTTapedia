import Mettapedia.GraphTheory.FourColor.StoppedRowCommandCheck

/-!
# Colour-name transport of shared repair histories

Zero-fixing colour permutations preserve actual proper stars and conjugate
every colour-pair command. Finite histories retain their common intermediate
fields. This transports a successful normalized repair to its original
colour names; it does not assume that every input has a successful repair.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowColourTransport

open RotationPatchCommands RotationPatchKempe
open GoertzelV24HexagonPairingTargetAwareBoundary
open CubicRotationByteCertificate StoppedRowCommandCheck

theorem normalizer_exists (a b c : Color) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ σ : Equiv.Perm Color, σ 0 = 0 ∧ σ a = red ∧ σ b = blue ∧ σ c = purple := by
  revert a b c
  decide +kernel

theorem inverse_zero (σ : Equiv.Perm Color) (hσ : σ 0 = 0) : σ.symm 0 = 0 := by
  apply σ.injective
  simpa only [Equiv.apply_symm_apply] using hσ.symm

theorem conjugate_pair (σ : Equiv.Perm Color) (hσ : σ 0 = 0)
    (pair : TaitColorPair) : ∃ q : TaitColorPair, ∀ x : Color,
      σ (Color.swap pair.colors.1 pair.colors.2 x) =
        Color.swap q.colors.1 q.colors.2 (σ x) := by
  revert σ pair
  decide +kernel

universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (RS : RotationSystem.{u,u,u} V E) (keep : V → Prop)

theorem admitted_relabel (σ : Equiv.Perm Color) (hσ : σ 0 = 0)
    {before after : E → Color} {pair : TaitColorPair} {flags : V → Bool}
    (h : Admitted RS keep before after pair flags) :
    ∃ q, Admitted RS keep (σ ∘ before) (σ ∘ after) q flags := by
  obtain ⟨q, hq⟩ := conjugate_pair σ hσ pair
  refine ⟨q, ?_⟩
  intro d hd
  change σ (after (RS.edgeOf d)) = _
  rw [h d hd]
  cases hf : flags (RS.vertOf d) with
  | false => simp [Function.comp_apply]
  | true => simpa [hf, Function.comp_apply] using hq (before (RS.edgeOf d))

/-- Three stages retain two literal common intermediate edge fields. -/
def ThreeCommands (before after : E → Color) : Prop :=
  ∃ one two : E → Color, ∃ p q r : TaitColorPair,
    ∃ a b c : V → Bool,
    Admitted RS keep before one p a ∧
    Admitted RS keep one two q b ∧ Admitted RS keep two after r c

theorem threeCommands_relabel (σ : Equiv.Perm Color) (hσ : σ 0 = 0)
    {before after : E → Color} (h : ThreeCommands RS keep before after) :
    ThreeCommands RS keep (σ ∘ before) (σ ∘ after) := by
  obtain ⟨one, two, p, q, r, a, b, c, h1, h2, h3⟩ := h
  obtain ⟨p', hp⟩ := admitted_relabel RS keep σ hσ h1
  obtain ⟨q', hq⟩ := admitted_relabel RS keep σ hσ h2
  obtain ⟨r', hr⟩ := admitted_relabel RS keep σ hσ h3
  exact ⟨σ ∘ one, σ ∘ two, p', q', r', a, b, c, hp, hq, hr⟩

/-- A finite history joins the exact same edge field at consecutive stages. -/
abbrev Reach := Relation.ReflTransGen (fun before after : E → Color =>
  ∃ pair flags, Admitted RS keep before after pair flags)

theorem threeCommands_reach {before after : E → Color}
    (h : ThreeCommands RS keep before after) : Reach RS keep before after := by
  obtain ⟨one, two, p, q, r, a, b, c, h1, h2, h3⟩ := h
  exact ((Relation.ReflTransGen.refl.tail ⟨p, a, h1⟩).tail
    ⟨q, b, h2⟩).tail ⟨r, c, h3⟩

theorem reach_proper {before after : E → Color}
    (h : Reach RS keep before after) (proper : LocalProper RS keep before) :
    LocalProper RS keep after := by
  induction h with
  | refl => exact proper
  | tail _ step ih =>
    obtain ⟨pair, flags, hs⟩ := step
    exact admitted_proper RS keep _ _ pair flags hs ih

theorem reach_relabel (σ : Equiv.Perm Color) (hσ : σ 0 = 0)
    {before after : E → Color} (h : Reach RS keep before after) :
    Reach RS keep (σ ∘ before) (σ ∘ after) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨pair, flags, hs⟩ := step
    obtain ⟨q, hq⟩ := admitted_relabel RS keep σ hσ hs
    exact ih.tail ⟨q, flags, hq⟩

variable {n m : Nat} [NeZero n] [NeZero m]

omit [NeZero n] in
theorem starProper_relabel (c : Code n m) (kept : Fin n → Prop)
    (σ : Equiv.Perm Color) (hσ : σ 0 = 0) {f : Fin m → Color}
    (proper : StarProper c kept f) : StarProper c kept (σ ∘ f) := by
  intro v hv
  constructor
  · intro i hzero
    exact (proper v hv).1 i (σ.injective (hzero.trans hσ.symm))
  · intro i j hij
    exact σ.injective.ne ((proper v hv).2 i j hij)

omit [NeZero n] in
theorem retains_relabel (c : Code n m) (kept : Fin n → Prop)
    (σ : Equiv.Perm Color) {before after : Fin m → Color}
    (h : Retains c kept before after) :
    Retains c kept (σ ∘ before) (σ ∘ after) := by
  intro v hv i
  exact congrArg σ (h v hv i)

/-- Every genuine Tait colouring supplies the literal three-slot predicate. -/
theorem starProper_of_tait (c : Code n m) (hc : c.Valid)
    (f : (c.rotation hc).EdgeColoring Color)
    (hf : (c.rotation hc).IsTaitEdgeColoring f) :
    StarProper c (fun _ => True) f := by
  let R := c.rotation hc
  intro v _
  constructor
  · exact fun i => hf (c.edge (v, i))
  · intro i j hij
    have he : R.edgeOf (v, i) ≠ R.edgeOf (v, j) := by
      intro h
      have hd := R.edgeOf_injOn_dartsAt v
        (by simp [RotationSystem.dartsAt, R])
        (by simp [RotationSystem.dartsAt, R]) h
      exact hij (congrArg Prod.snd hd)
    exact f.map_rel' ⟨he, v,
      R.mem_endpoints_iff.mpr ⟨(v, i), R.mem_dartsOn.mpr rfl, rfl⟩,
      R.mem_endpoints_iff.mpr ⟨(v, j), R.mem_dartsOn.mpr rfl, rfl⟩⟩

end Mettapedia.GraphTheory.FourColor.StoppedRowColourTransport
