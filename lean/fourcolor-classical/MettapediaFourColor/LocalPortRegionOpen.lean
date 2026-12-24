import MettapediaFourColor.LocalPortRegionSpares

/-!
# Finding an exit from just one pair of matchings

Keep all edges outside the partner. Also open every edge incident
with a spare circuit. For facial spares, ordinary reachability in
this graph decides whether a single complete partner can finish.
The test uses neither a list of partners nor advance knowledge
of any successful choice.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Bank
variable {d : K.Dart} {B E J : Face D → F2} {u v : Face D} {N : SimpleGraph V}

def OpenEdge (K F H : SimpleGraph V) (x y i j : V) :=
  (K \ H).Adj i j ∨ K.Adj i j ∧ ¬ Belt.either K F x y i

omit [DecidableEq V] in
include g in
theorem pooled_edge (q : Partner K F H x y) :
    (pooled K F x y).Adj i j ↔ OpenEdge K F H x y i j := by
  constructor
  · rintro ⟨N,p,e,a⟩
    by_cases h : Belt.either K F x y i
    · exact .inl ⟨e,fun t => a (Five.forced g q p h t)⟩
    exact .inr ⟨e,h⟩
  rintro (e|⟨e,a⟩)
  · exact ⟨_,q,e⟩
  by_cases m : F.Adj i j
  · exact ⟨_,q,q.off_other m (fun u => a (.inl (u ▸ Reachable.refl _)))
      (fun u => a (.inr (u ▸ Reachable.refl _)))⟩
  exact q.spare g ⟨e,m⟩ (fun u => a (.inl u)) (fun u => a (.inr u))

include sphere g in
theorem open_iff (q : Partner K F H d.fst d.snd) (fac : Facial D F d) :
    Relation.ReflTransGen (OpenEdge K F H d.fst d.snd) d.fst d.snd ↔
      ∃ N, Partner K F N d.fst d.snd ∧ Ready K N := by
  rw [← pooled_iff sphere g (fac.separate sphere g q.first q.mark.1) ⟨_,q⟩,
    reachable_iff_reflTransGen]
  have eq : OpenEdge K F H d.fst d.snd = (pooled K F d.fst d.snd).Adj :=
    funext fun _ => funext fun _ => propext (pooled_edge g q).symm
  rw [eq]

include sphere g in
theorem pentagon {m : V} (u : Local.Rim K (around D) i j k l m)
    (t : Partner K F M i j) (apart : ¬ (K \ F).Reachable i j)
    (q : Partner K F H k l) (fac : Facial D F ⟨(k, l), u.kl⟩)
    (path : Relation.ReflTransGen (OpenEdge K F H k l) k l) :
    ∃ s : Five.Stage K ![i,j,k,l,m], s.pos = 0 ∧ s.now = F ∧ Five.Wins D s := by
  obtain ⟨N,a,b⟩ := (open_iff sphere g q fac).mp path
  obtain ⟨s,w,e,_,v⟩ := Five.at_exit sphere g u t apart a b
  exact ⟨s,w,e,v⟩

include sphere g in
theorem improve {z : V → F2} {U : Finset V} (state : Narrow K z U)
    (q : Partner K F H d.fst d.snd) (fac : Facial D F d)
    (path : Relation.ReflTransGen (OpenEdge K F H d.fst d.snd) d.fst d.snd) :
    ∃ t, Better K z t := by
  obtain ⟨_,_,a,_,b,f⟩ := (open_iff sphere g q fac).mp path
  exact gain_of_tait g state (duet_finish g a b f)

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
