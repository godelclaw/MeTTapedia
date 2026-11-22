import MettapediaFourColor.KempeBoundaryReflection
import MettapediaFourColor.KempeBoundaryFan

/-!
# Complete graph boundary relations under geometric symmetries

Graph isomorphisms transport the entire colouring witness. Reversing or
recentring the boundary preserves Kempe closure with its ordered trace.
-/
namespace FourColor.GraphTraceSymmetry

open KempeBoundarySplit

theorem iso_trace {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ports : List V) (et : List Color) :
    GraphTrace G ports et ↔ GraphTrace H (ports.map e) et := by
  constructor
  · rintro ⟨k,rfl⟩
    let moved : H.Coloring Color := .mk (fun w => k (e.symm w))
      (fun edge => k.valid (e.symm.map_rel_iff.mpr edge))
    refine ⟨moved,?_⟩
    change trace (ports.map k) = trace ((ports.map e).map (fun w => k (e.symm w)))
    simp [List.map_map,Function.comp_def]
  · rintro ⟨k,rfl⟩
    let moved : G.Coloring Color := .mk (fun v => k (e v))
      (fun edge => k.valid (e.map_rel_iff.mpr edge))
    refine ⟨moved,?_⟩
    change trace ((ports.map e).map k) = trace (ports.map (fun v => k (e v)))
    rw [List.map_map]
    rfl

theorem iso_closed {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ports : List V) (closed : KempeClosed (GraphTrace G ports)) :
    KempeClosed (GraphTrace H (ports.map e)) := by
  have same : GraphTrace G ports = GraphTrace H (ports.map e) :=
    funext fun et => propext (iso_trace e ports et)
  rwa [← same]

theorem reverse_closed {V : Type*} (G : SimpleGraph V) (ports : List V)
    (closed : KempeClosed (GraphTrace G ports)) :
    KempeClosed (GraphTrace G ports.reverse) := by
  have same : GraphTrace G ports.reverse =
      Rotated (KempeBoundaryReflection.Reflected (GraphTrace G ports)) := by
    funext et
    apply propext
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨(trace (ports.map k)).reverse,?_,k,by simp⟩
      rw [List.map_reverse,trace_reverse]
    · rintro ⟨es,rfl,k,atK⟩
      have equal : es = (trace (ports.map k)).reverse := by
        simpa only [List.reverse_reverse] using congrArg List.reverse atK
      exact ⟨k,by rw [equal,List.map_reverse,trace_reverse]⟩
  rw [same]
  exact KempeBoundarySplit.closed_rotated (KempeBoundaryReflection.closed_reflected closed)

theorem rotate_closed {V : Type*} (G : SimpleGraph V) (ports : List V) (n : ℕ)
    (closed : KempeClosed (GraphTrace G ports)) :
    KempeClosed (GraphTrace G (ports.rotate n)) := by
  have same : GraphTrace G (ports.rotate n) = KempeBoundaryFan.Rotate (GraphTrace G ports) n := by
    funext et
    apply propext
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨trace (ports.map k),by rw [List.map_rotate,trace_rotate],k,rfl⟩
    · rintro ⟨es,rfl,k,rfl⟩
      exact ⟨k,by rw [List.map_rotate,trace_rotate]⟩
  rw [same]
  exact KempeBoundaryFan.closed_rotate closed n

end FourColor.GraphTraceSymmetry
