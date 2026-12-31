import MettapediaFourColor.ShoreCutGlue

/-!
# Colouring every proper connected partition from disk contractions
-/
namespace FourColor.Augment.Local.Port.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open PhysicalKempeBoundary QuotientDartGeometry SingleClusterQuotient
variable {V U : Type} {G : SimpleGraph V} {q : V → U} {S T : Set V} {x y : V}

variable [Finite V]

theorem Supply.unseparated (small : Supply G) (u : Pieces G q)
    (out : ∀ r, Solid G (RegionOf q (q r))ᶜ)
    (d : G.Dart) (e : q d.fst = q d.snd) : ∃ p, OnPieces G q p := by
  by_cases k : ∀ i j, q i = q j
  · exact ⟨fun _ => 0,fun _ _ _ => iff_of_true rfl (k _ _)⟩
  let f := Set.rangeFactorization q
  have disks : Disks G f := by
    have eq (r) : RegionOf f (f r) = RegionOf q (q r) := by
      ext z
      exact Subtype.ext_iff
    constructor
    · rintro ⟨_,r,rfl⟩
      change (G.induce (RegionOf f (f r))).Connected
      rw [eq]
      exact (u _).connected ⟨r,rfl⟩
    · rintro ⟨_,r,rfl⟩
      change (G.induce (RegionOf f (f r))ᶜ).Connected
      rw [eq]
      apply (out r).connected
      by_contra n
      apply k
      have all (i) : q i = q r := by
        by_contra a
        exact n ⟨i,a⟩
      exact fun i j => (all i).trans (all j).symm
  obtain ⟨c⟩ := small f disks d (Subtype.ext e)
  refine ⟨fun i => palette (c (f i)),?_⟩
  intro i j edge
  constructor
  · exact fun h => by
      by_contra bad
      exact palette.injective.ne
        (c.valid (map_adj_apply' edge (show f i ≠ f j from
          fun b => bad (congrArg Subtype.val b)))) h
  · exact fun h => congrArg (palette ∘ c) (show f i = f j from Subtype.ext h)

/-- Every connected partition with a contracted edge inherits one
colouring. A separating fibre is shared as a cut vertex. The two
recursive inputs each keep the contracted edge and separate strictly
fewer ordered pairs than the parent partition. -/
theorem Supply.quotient (small : Supply G) (conn : G.Connected)
    (u : Pieces G q) (d : G.Dart) (e : q d.fst = q d.snd) :
    ∃ p, OnPieces G q p := by
  let : Fintype V := Fintype.ofFinite _
  suffices ∀ n : ℕ, ∀ {f : V → U}, (splitPairs f).card = n →
      Pieces G f → f d.fst = f d.snd → ∃ p, OnPieces G f p from
    this _ rfl u e
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro f rfl pieces iden
    by_cases k : ∃ r t i j, Apart G f (f r) t ∧ f i ≠ f r ∧ f j ≠ f r ∧ t i ∧ ¬ t j
    · obtain ⟨r,t,i,j,a,b,c,l,w⟩ := k
      obtain ⟨p,hp⟩ := ih _ (a.decrease pieces rfl b l) rfl
        (a.pieces pieces conn (r := r) rfl) (a.respects pieces iden)
      obtain ⟨s,hs⟩ := ih _ (a.other.decrease pieces rfl c w) rfl
        (a.other.pieces pieces conn (r := r) rfl) (a.other.respects pieces iden)
      exact a.join pieces conn rfl hp hs
    refine small.unseparated pieces ?_ d iden
    intro r t a i j b c l
    exact Classical.byContradiction fun w => k ⟨r,t,i,j,a,b,c,l,w⟩

theorem Supply.contracts (small : Supply G) (conn : G.Connected)
    (u : Pieces G q) (ne : ¬ Function.Injective q) : ∃ p, OnPieces G q p := by
  have pair : ∃ i j, q i = q j ∧ i ≠ j := by
    by_contra k
    exact ne fun i j h => Classical.byContradiction fun b => k ⟨i,j,h,b⟩
  obtain ⟨i,j,e,b⟩ := pair
  obtain ⟨z,k,h⟩ := (u (q j)).edge (x := i) (y := j) e rfl b
  exact small.quotient conn u ⟨(i,z),h⟩ (e.trans (Eq.symm k))

end
end FourColor.Augment.Local.Port.Region
