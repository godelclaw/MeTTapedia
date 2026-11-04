import MettapediaFourColor.AntiprismAdjacency
import MettapediaFourColor.SphericalCliqueSeparators
import MettapediaFourColor.IntrinsicCliqueAtoms

/-!
# Capped antiprisms are indecomposable pieces

Removing a clique of at most three vertices leaves the graph connected.
If a pole is removed, its opposite ring and pole remain. If neither pole
is removed, one intact vertical edge joins the two remaining pole stars.
Thus these minimum-five examples cannot be reduced by a clique separator.
-/

namespace FourColor.AntiprismDarts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness CliqueSeparatorColouring IntrinsicCliqueAtoms

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

include root in
theorem intact_column (s : Finset (Vertex I)) (small : s.card ≤ 3)
    (size : 4 ≤ Fintype.card I) :
    ∃ i, Sum.inl (false,i) ∉ s ∧ Sum.inl (true,i) ∉ s := by
  let index : Vertex I → I := fun v => match v with
    | .inl (_,i) => i
    | .inr _ => root
  have absent : ∃ i, i ∉ s.image index := by
    by_contra none
    push Not at none
    have full : (Finset.univ : Finset I) ⊆ s.image index := fun i _ => none i
    have count := Finset.card_le_card full
    have image := Finset.card_image_le (s := s) (f := index)
    rw [Finset.card_univ] at count
    omega
  obtain ⟨i,missing⟩ := absent
  exact ⟨i,fun h => missing (Finset.mem_image.mpr ⟨.inl (false,i),h,rfl⟩),
    fun h => missing (Finset.mem_image.mpr ⟨.inl (true,i),h,rfl⟩)⟩

theorem clique_complement_connected (s : Finset (Vertex I))
    (clique : (rotationPrimalGraph (system c root noFixed)).IsClique (s : Set (Vertex I)))
    (small : s.card ≤ 3) (size : 4 ≤ Fintype.card I) :
    ((rotationPrimalGraph (system c root noFixed)).induce {v | v ∉ s}).Connected := by
  let G := rotationPrimalGraph (system c root noFixed)
  let H := G.induce {v | v ∉ s}
  by_cases north : Sum.inr false ∈ s
  · have south : Sum.inr true ∉ s := fun hit =>
      poles_not_adj c root noFixed false true (clique north hit (by simp))
    have bottom (i : I) : Sum.inl (true,i) ∉ s := fun hit =>
      pole_other_not_adj c root noFixed false i (clique north hit (by simp))
    let base : {v : Vertex I // v ∉ s} := ⟨.inr true,south⟩
    letI : Nonempty {v : Vertex I // v ∉ s} := ⟨base⟩
    have reaches (v : {v : Vertex I // v ∉ s}) : H.Reachable base v := by
      rcases v with ⟨⟨side,i⟩ | pole,valid⟩
      · cases side
        · have first : H.Adj base ⟨.inl (true,i),bottom i⟩ := pole_adj c root noFixed true i
          have second : H.Adj ⟨.inl (true,i),bottom i⟩ ⟨.inl (false,i),valid⟩ :=
            (belt_adj c root noFixed i).symm
          exact first.reachable.trans second.reachable
        · exact (show H.Adj base ⟨.inl (true,i),valid⟩ from pole_adj c root noFixed true i).reachable
      · cases pole
        · exact False.elim (valid north)
        · exact .rfl
    exact { preconnected := fun u v => (reaches u).symm.trans (reaches v), nonempty := ⟨base⟩ }
  · by_cases south : Sum.inr true ∈ s
    · have top (i : I) : Sum.inl (false,i) ∉ s := fun hit =>
        pole_other_not_adj c root noFixed true i (clique south hit (by simp))
      let base : {v : Vertex I // v ∉ s} := ⟨.inr false,north⟩
      letI : Nonempty {v : Vertex I // v ∉ s} := ⟨base⟩
      have reaches (v : {v : Vertex I // v ∉ s}) : H.Reachable base v := by
        rcases v with ⟨⟨side,i⟩ | pole,valid⟩
        · cases side
          · exact (show H.Adj base ⟨.inl (false,i),valid⟩ from pole_adj c root noFixed false i).reachable
          · have first : H.Adj base ⟨.inl (false,i),top i⟩ := pole_adj c root noFixed false i
            have second : H.Adj ⟨.inl (false,i),top i⟩ ⟨.inl (true,i),valid⟩ :=
              belt_adj c root noFixed i
            exact first.reachable.trans second.reachable
        · cases pole
          · exact .rfl
          · exact False.elim (valid south)
      exact { preconnected := fun u v => (reaches u).symm.trans (reaches v), nonempty := ⟨base⟩ }
    · obtain ⟨i,top,bottom⟩ := intact_column root s small size
      let base : {v : Vertex I // v ∉ s} := ⟨.inr false,north⟩
      letI : Nonempty {v : Vertex I // v ∉ s} := ⟨base⟩
      let other : {v : Vertex I // v ∉ s} := ⟨.inr true,south⟩
      have bridge : H.Reachable base other := by
        have first : H.Adj base ⟨.inl (false,i),top⟩ := pole_adj c root noFixed false i
        have middle : H.Adj ⟨.inl (false,i),top⟩ ⟨.inl (true,i),bottom⟩ := belt_adj c root noFixed i
        have last : H.Adj ⟨.inl (true,i),bottom⟩ other := (pole_adj c root noFixed true i).symm
        exact (first.reachable.trans middle.reachable).trans last.reachable
      have reaches (v : {v : Vertex I // v ∉ s}) : H.Reachable base v := by
        rcases v with ⟨⟨side,j⟩ | pole,valid⟩
        · cases side
          · exact (show H.Adj base ⟨.inl (false,j),valid⟩ from pole_adj c root noFixed false j).reachable
          · exact bridge.trans
              (show H.Adj other ⟨.inl (true,j),valid⟩ from pole_adj c root noFixed true j).reachable
        · cases pole
          · exact .rfl
          · exact bridge
      exact { preconnected := fun u v => (reaches u).symm.trans (reaches v), nonempty := ⟨base⟩ }

theorem atomic (size : 4 ≤ Fintype.card I) :
    IsAtom (rotationPrimalGraph (system c root noFixed)) Finset.univ := by
  let G := rotationPrimalGraph (system c root noFixed)
  rintro ⟨left,right,split⟩
  let s := left ∩ right
  have connected := clique_complement_connected c root noFixed s split.clique split.small size
  obtain ⟨u,ul,ur⟩ := SphericalCliqueSeparators.exclusive_left G split
  obtain ⟨v,vr,vl⟩ := SphericalCliqueSeparators.exclusive_left G
    (CliqueShoreGeometry.reverse_split G split)
  have uout : u ∉ s := fun hit => ur (Finset.mem_inter.mp hit).2
  have vout : v ∉ s := fun hit => vl (Finset.mem_inter.mp hit).1
  have stays {a b : {x : Vertex I // x ∉ s}}
      (walk : (G.induce {x | x ∉ s}).Walk a b) (start : a.val ∈ left) : b.val ∈ left := by
    induction walk with
    | nil => exact start
    | @cons a b _ edge rest ih =>
      apply ih
      apply SphericalCliqueSeparators.neighbour_stays G split start
      · exact fun hit => a.property (Finset.mem_inter.mpr ⟨start,hit⟩)
      · exact edge
  obtain ⟨walk⟩ := connected (⟨u,uout⟩ : {x : Vertex I // x ∉ s}) ⟨v,vout⟩
  exact vl (stays walk ul)

end
end FourColor.AntiprismDarts
