import Mettapedia.Combinatorics.WitnessRigidity.ShortHingeFour

/-!
# Short induced squares of the distance graph cannot occur
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V} {g : ℕ}

noncomputable section

theorem compare (x y : V) (G : SimpleGraph V) :
    clip G 4 x y = min 4 (clip G 6 x y) := by
  unfold clip
  split <;> omega

/-- Beyond girth nine the last odd triangle of short distances disappears. -/
theorem all_short (hg : 10 ≤ G.egirth) (hx : x ≠ z) (hy : y ≠ z) (hne : x ≠ y)
    (hxy : clip G 4 x y ≤ 3) (hxz : clip G 4 x z ≤ 3) (hyz : clip G 4 y z ≤ 3) :
    (clip G 4 x y + (clip G 4 x z + clip G 4 y z)) % 2 = 0 := by
  have ha := compare x y G
  have hb := compare x z G
  have hc := compare y z G
  have h10 : (↑(10 : ℕ) : ℕ∞) ≤ G.egirth := by simpa using hg
  have h := parity h10 (by decide : 0 < 6) hx hy hne (by omega) (by omega)
  omega

/-- Neither diagonal has a short link. The four short sides must have
total length at least the girth lower bound. -/
theorem square (hg : g ≤ G.egirth)
    (hx : x ≠ u) (hy : y ≠ u) (hx' : x ≠ v) (hy' : y ≠ v) (hne : x ≠ y)
    (ha : clip G 4 x u ≤ 3) (hb : clip G 4 x v ≤ 3)
    (hc : clip G 4 y u ≤ 3) (hd : clip G 4 y v ≤ 3)
    (he : clip G 4 x y = 4) (hf : clip G 4 u v = 4) :
    g ≤ clip G 4 x u + clip G 4 y u + clip G 4 x v + clip G 4 y v := by
  have refine_clip (a b : V) (h : clip G 4 a b ≤ 3) : clip G 6 a b = clip G 4 a b := by
    have := compare a b G
    omega
  have h₁ := refine_clip x u ha
  have h₂ := refine_clip x v hb
  have h₃ := refine_clip y u hc
  have h₄ := refine_clip y v hd
  have l := triangle G 6 x y u
  have r := triangle G 6 x y v
  rw [symm G 6 u y] at l
  rw [symm G 6 v y] at r
  by_contra! h
  have f := four hg (by decide : 0 < 6) hx hy hx' hy' hne (by omega) (by omega)
    (by omega) (by omega)
  have := compare x y G
  have := compare u v G
  omega

structure ShortGeometry (g : ℕ) (d : V → V → ℕ) : Prop extends Geometry d where
  short : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → d x y ≤ 3 → d x z ≤ 3 → d y z ≤ 3 →
    (d x y + (d x z + d y z)) % 2 = 0
  cycle : ∀ x y u v, x ≠ y → x ≠ u → y ≠ u → x ≠ v → y ≠ v →
    d x u ≤ 3 → d x v ≤ 3 → d y u ≤ 3 → d y v ≤ 3 → d x y = 4 → d u v = 4 →
    g ≤ d x u + d y u + d x v + d y v

theorem short_geometry (h : 10 ≤ g) (hg : g ≤ G.egirth) :
    ShortGeometry g (clip G 4) := by
  have h10 : 10 ≤ G.egirth := le_trans (by exact_mod_cast h) hg
  exact ⟨geometry (le_trans (by decide : (9 : ℕ∞) ≤ 10) h10),
    fun _ _ _ a b c => all_short h10 b c a,fun _ _ _ _ a b c d e => square hg b c d e a⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ShortHinge
