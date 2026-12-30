import MettapediaFourColor.LocalPortLoomIso

/-!
# The reflection exchanging the two strips
-/
namespace FourColor.Augment.Local.Port.Vertex.Loom
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

def reflect : V → V := ![13,7,14,20,12,5,6,1,8,15,19,11,4,0,2,9,17,16,18,10,3]

theorem reflect_twice : ∀ v, reflect (reflect v) = v := by decide +kernel

theorem reflected : ∀ e ∈ body, (reflect e.1, reflect e.2) ∈ body ∨
    (reflect e.2, reflect e.1) ∈ body := by decide +kernel

variable {n m : Bool → ℕ}

def Reverse (n m : Bool → ℕ) := ∀ i, n i = m (!i)

theorem Reverse.flip (d : Reverse n m) : Reverse m n := by
  intro i
  simpa only [Bool.not_not] using (d (!i)).symm

def mirror (d : Reverse n m) : W n → W m
  | .inl v => .inl (reflect v)
  | .inr ⟨i,j,k⟩ => .inr ⟨!i,Fin.cast (d i) j,k⟩

theorem back (d : Reverse n m) : Function.LeftInverse (mirror d.flip) (mirror d) := by
  rintro (v|⟨i,j,k⟩)
  · change Sum.inl (reflect (reflect v)) = _
    rw [reflect_twice]
  · cases i <;> rfl

theorem forth (d : Reverse n m) : Function.RightInverse (mirror d.flip) (mirror d) :=
  back d.flip

theorem strip (d : Reverse n m) (i : Bool) :
    (support.longEdges n i).map (duoMap (mirror d)) = support.longEdges m (!i) := by
  unfold Frame.longEdges
  simp only [band_map]
  cases i
  · exact band_reindex (d false) _ _ _ _ _ (fun _ => rfl)
  · exact band_reindex (d true) _ _ _ _ _ (fun _ => rfl)

theorem map_old (d : Reverse n m) {u v : W n}
    (mem : (u, v) ∈ support.core.map (Prod.map Sum.inl Sum.inl)) :
    (outside m).Adj (mirror d u) (mirror d v) := by
  obtain ⟨⟨a,b⟩,h,e⟩ := List.mem_map.mp mem
  change ((Sum.inl a, Sum.inl b) : W n × W n) = (u,v) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rcases reflected (a,b) h with eq|eq
  · exact bare m eq
  · exact (bare m eq).symm

theorem reflect_edge (d : Reverse n m) ⦃u v : W n⦄ (e : (outside n).Adj u v) :
    (outside m).Adj (mirror d u) (mirror d v) := by
  have ne := fun eq => e.ne ((back d).injective eq)
  have link (i : Bool) {x y : W n} (mem : (x, y) ∈ support.longEdges n i) :
      (mirror d x, mirror d y) ∈ support.longEdges m (!i) := by
    rw [← strip d i]
    exact List.mem_map.mpr ⟨(x,y),mem,rfl⟩
  rcases e.2 with (mem|⟨i,a⟩)|(mem|⟨i,a⟩)
  · exact map_old d mem
  · exact ⟨ne,.inl (.inr ⟨_,link i a⟩)⟩
  · exact (map_old d mem).symm
  · exact ⟨ne,.inr (.inr ⟨_,link i a⟩)⟩

theorem reflect_graph (d : Reverse n m) ⦃u v : W n⦄ (e : (whole n).Adj u v) :
    (whole m).Adj (mirror d u) (mirror d v) := by
  rcases e with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sub m (reflect_edge d a)
  · exact (disputed m).symm
  · exact disputed m

theorem reflect_open (d : Reverse n m) {x : W n} ⦃u v : W n⦄
    (e : (Restore.holeAt (whole n) x).Adj u v) :
    (Restore.holeAt (whole m) (mirror d x)).Adj (mirror d u) (mirror d v) :=
  ⟨(back d).injective.ne e.1,(back d).injective.ne e.2.1,reflect_graph d e.2.2⟩

theorem reflect_fold (d : Reverse n m) (v : W n) :
    support.fold m (mirror d v) = reflect (support.fold n v) := by
  rcases v with v | ⟨i,j,k⟩
  · rfl
  · cases i <;> fin_cases k <;> rfl

theorem mirror_cover (d : Reverse n m) :
    ∃ i a, cover n 3 = rename i a ∘ (initial m ∘ mirror d) := by
  obtain ⟨i,a,e⟩ := (show ∃ i a, ∀ v, paint 3 v = rename i a (paint 0 (reflect v))
    by decide +kernel)
  refine ⟨i,a,?_⟩
  funext v
  simp only [cover,initial,Function.comp_apply,reflect_fold]
  exact e _

end Hexagon

end
end FourColor.Augment.Local.Port.Vertex.Loom
