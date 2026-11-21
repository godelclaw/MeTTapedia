import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected graph fibres compose through exact graph images

A path in a graph image lifts through connected fibres. Consequently every
connected quotient region has a connected preimage. Outside a marked core,
singleton fibres preserve the complete induced exterior graph observation.
-/
namespace FourColor.SourceConnectedFibres
open SimpleGraph

noncomputable section
variable {V W X : Type*} (G : SimpleGraph V) (q : V → W)

def Connected : Prop := ∀ w, (G.induce {v | q v = w}).Preconnected

def SingleCore (core : W) : Prop := ∀ u v, q u = q v → u = v ∨ q u = core


theorem of_injective (injective : Function.Injective q) : Connected G q := by
  intro w
  have unique : Subsingleton {v | q v = w} := by
    constructor
    intro u v
    exact Subtype.ext (injective (u.property.trans v.property.symm))
  let : Subsingleton {v | q v = w} := unique
  exact SimpleGraph.Preconnected.of_subsingleton

theorem preimage (fibres : Connected G q) (region : Set W)
    (connected : ((G.map q).induce region).Preconnected) :
    (G.induce (q ⁻¹' region)).Preconnected := by
  let H := G.induce (q ⁻¹' region)
  have same (u v : q ⁻¹' region) (equal : q u.val = q v.val) : H.Reachable u v := by
    let embed : (G.induce {x | q x = q u.val}) →g H :=
      ⟨fun x => ⟨x.val,by
        change q x.val ∈ region
        rw [show q x.val = q u.val from x.property]
        exact u.property⟩,
        fun edge => edge⟩
    have route := fibres (q u.val) ⟨u.val,rfl⟩ ⟨v.val,equal.symm⟩
    exact route.map embed
  have lift {a b : region} (walk : ((G.map q).induce region).Walk a b) :
      ∀ u v : q ⁻¹' region, q u.val = a.val → q v.val = b.val → H.Reachable u v := by
    induction walk with
    | nil =>
      intro u v first second
      exact same u v (first.trans second.symm)
    | @cons a b c adjacent walk ih =>
      intro u v first last
      obtain ⟨_,x,y,edge,atX,atY⟩ := adjacent
      let left : q ⁻¹' region := ⟨x,by change q x ∈ region; rw [atX]; exact a.property⟩
      let right : q ⁻¹' region := ⟨y,by change q y ∈ region; rw [atY]; exact b.property⟩
      have across : H.Adj left right := edge
      exact (same u left (first.trans atX.symm)).trans
        (across.reachable.trans (ih right v atY last))
  intro u v
  obtain ⟨walk⟩ := connected ⟨q u.val,u.property⟩ ⟨q v.val,v.property⟩
  exact lift walk u v rfl rfl


theorem preimage_connected (fibres : Connected G q) (onto : Function.Surjective q)
    (region : Set W) (connected : ((G.map q).induce region).Connected) :
    (G.induce (q ⁻¹' region)).Connected := by
  obtain ⟨w⟩ := connected.nonempty
  obtain ⟨v,same⟩ := onto w.val
  let : Nonempty (q ⁻¹' region) := ⟨⟨v,by change q v ∈ region; rw [same]; exact w.property⟩⟩
  exact ⟨preimage G q fibres region connected.preconnected⟩

theorem outside_adjacency (core : W) (unique : SingleCore q core)
    {u v : V} (first : q u ≠ core) (second : q v ≠ core) :
    (G.map q).Adj (q u) (q v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨_,x,y,edge,atX,atY⟩
    have left : x = u := by
      rcases unique x u atX with same | atCore
      · exact same
      · exact (first (atX.symm.trans atCore)).elim
    have right : y = v := by
      rcases unique y v atY with same | atCore
      · exact same
      · exact (second (atY.symm.trans atCore)).elim
    simpa only [left,right] using edge
  · intro edge
    apply SimpleGraph.map_adj_apply' edge
    intro same
    rcases unique u v same with equal | atCore
    · exact edge.ne equal
    · exact first atCore

theorem comp (fibres : Connected G q) (r : W → X)
    (next : Connected (G.map q) r) : Connected G (r ∘ q) := by
  intro x
  exact preimage G q fibres {w | r w = x} (next x)

theorem of_single_core (core : W) (unique : SingleCore q core)
    (connected : (G.induce {v | q v = core}).Preconnected) : Connected G q := by
  intro w
  by_cases same : w = core
  · subst w
    exact connected
  · have uniqueVertex : Subsingleton {v | q v = w} := by
      constructor
      intro u v
      apply Subtype.ext
      rcases unique u.val v.val (u.property.trans v.property.symm) with equal | atCore
      · exact equal
      · exact (same (u.property.symm.trans atCore)).elim
    let : Subsingleton {v | q v = w} := uniqueVertex
    exact SimpleGraph.Preconnected.of_subsingleton

theorem single_comp (core : W) (unique : SingleCore q core) (r : W → X)
    (nextCore : X) (next : SingleCore r nextCore) (marked : r core = nextCore) :
    SingleCore (r ∘ q) nextCore := by
  intro u v equal
  rcases next (q u) (q v) equal with same | atCore
  · rcases unique u v same with equal | atOld
    · exact Or.inl equal
    · exact Or.inr ((congrArg r atOld).trans marked)
  · exact Or.inr atCore

end
end FourColor.SourceConnectedFibres
