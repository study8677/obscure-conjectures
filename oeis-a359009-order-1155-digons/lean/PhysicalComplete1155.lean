import NoUnbounded1155
import ChartDigon1155
import BoundedAffine1155

namespace N1155
open A359AllOrder IntCap AwgnCompletion Lean.Grind Lean.Grind.OrderedRing A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem chart_image_bounded1155 (a : Point R) (n : (frame a).normSq≠0)
    (S : PlaneSet) (H : Bounded S) : Bounded ((chartToPhysical1155 a n).symm.image S) := by
  let T := (chartToPhysical1155 a n).symm
  obtain ⟨B,HB⟩ := H
  obtain ⟨D,HD⟩ := orient_translated_box1155 (frame a) (centerA a) B
  refine ⟨D,?_⟩
  intro p hp
  let q := T.inv p
  have he : chart a q=p := T.ti p
  have h := HD q (HB q hp)
  change -D<(chart a q).x ∧ (chart a q).x<D ∧ -D<(chart a q).y ∧ (chart a q).y<D at h
  rwa [he] at h

theorem graph_digon_from_physical1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (w : Point R) (wa : away P.carriers w)
    (D : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    let T := chartToPhysical1155 P.gen n
    GraphDigon P.gen (T.symm.image (ConnectedComponent (away P.carriers) w)) := by
  let T := chartToPhysical1155 P.gen n
  let G := GraphRegular P.gen
  let H := GraphAway P.gen
  let S := ConnectedComponent (away P.carriers) w
  let F := T.symm.image S
  obtain ⟨awayEq,regularEq⟩ := chart_to_physical_sets1155 P n
  have aw : T.image H=away P.carriers := awayEq
  have rg : T.image G=regular P.carriers P.marks := regularEq
  have imageF : T.image F=S := T.symm.undo S
  have wA : H (T.inv w) := by
    change T.image H w
    rwa [aw]
  have Fc (p : Point R) : F p ↔ ConnectedComponent H (T.inv w) p := by
    change S (T.to p) ↔ _
    have g := T.component_iff H (T.inv w) p
    rwa [aw,T.ti] at g
  obtain ⟨E,J,neq,e,j,only⟩ := D
  have Hbd : Bounded S :=
    all_physical_digons_bounded1155 P w wa ⟨E,J,neq,e,j,only⟩
  have Fbd : Bounded F := chart_image_bounded1155 P.gen n S Hbd
  have back (U : PlaneSet) (u : boundaryEdgeOf (regularBoundary P.carriers P.marks w) U) :
      ConnectedEdgeOf G (T.symm.image U) ∧
        ∀ p,T.symm.image U p→FrontierOf F p := by
    obtain ⟨x,hx,eq⟩ := edge_of_boundary_is_regular_component1155 _ _ _ U u
    have b : boundaryEdgeOf (T.image G) (T.image (T.symm.image U)) := by
      have TU : T.image (T.symm.image U)=U := T.symm.undo U
      rw [rg,TU]
      exact ⟨x,hx.1,fun p=>by rw [eq]⟩
    refine ⟨(edge_chart_equivalence1155 T G _).mpr b,?_⟩
    intro p hp
    apply (T.frontier_image F p).mp
    rw [imageF]
    change U (T.to p) at hp
    rw [eq] at hp
    exact regular_component_stays_front1155 _ _ _ _ _ hp hx.2
  have forward (U : PlaneSet) (u : ConnectedEdgeOf G U) (uf : ∀ p,U p→FrontierOf F p) :
      boundaryEdgeOf (regularBoundary P.carriers P.marks w) (T.image U) := by
    have b := (edge_chart_equivalence1155 T G U).mp u
    rw [rg] at b
    have fr (p : Point R) (hp : T.image U p) : onFrontier S p := by
      have h := (T.frontier_image F (T.inv p)).mpr (uf _ hp)
      rwa [T.ti,imageF] at h
    obtain ⟨x,hx,I⟩ := b
    have xU := (I x).mpr (component_own_point _ _ hx)
    refine ⟨x,⟨hx,fr x xU⟩,?_⟩
    intro p
    constructor
    · intro pU
      obtain ⟨K,kc,ks,kx,kp⟩ := (I p).mp pU
      refine ⟨K,kc,fun z hz=>⟨ks z hz,fr z ?_⟩,kx,kp⟩
      exact (I z).mpr ⟨K,kc,ks,kx,hz⟩
    · rintro ⟨K,kc,ks,kx,kp⟩
      exact (I p).mpr ⟨K,kc,fun z hz=>(ks z hz).1,kx,kp⟩
  have e' := back _ e
  have j' := back _ j
  refine ⟨⟨⟨T.inv w,wA,Fc⟩,Fbd⟩,T.symm.image E,T.symm.image J,T.symm.image_neq _ _ neq,
    e'.1,e'.2,j'.1,j'.2,?_⟩
  intro U u uf
  have ax := only _ (forward U u uf)
  rcases ax with x|x
  · exact Or.inl ((T.undo U).symm.trans (congrArg T.symm.image x))
  · exact Or.inr ((T.undo U).symm.trans (congrArg T.symm.image x))

def PhysicalDigon1155 (P : Polygon 1155) (F : PlaneSet) : Prop :=
  ∃ w, away P.carriers w ∧ F=ConnectedComponent (away P.carriers) w ∧
    twoBoundaryEdges (regularBoundary P.carriers P.marks w)

theorem physical_face_list_from_chart1155 (P : Polygon 1155) (n : (frame P.gen).normSq≠0)
    (faces : List PlaneSet) (hn : faces.length=2310) (hd : faces.Nodup)
    (h : ∀ F,GraphDigon P.gen F ↔ F∈faces) :
    ∃ full : List PlaneSet,full.length=2310 ∧ full.Nodup ∧
      ∀ F,PhysicalDigon1155 P F ↔ F∈full := by
  let T := chartToPhysical1155 P.gen n
  refine ⟨faces.map T.image,by rw [List.length_map,hn],?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact hd.imp (fun no yes=>no (show _ by
      have p := congrArg T.symm.image yes
      rwa [T.undo,T.undo] at p))
  · intro F
    constructor
    · rintro ⟨w,wa,rfl,K⟩
      apply List.mem_map.mpr
      exact ⟨T.symm.image _,(h _).mp (graph_digon_from_physical1155 P n w wa K),T.symm.undo _⟩
    · intro b
      obtain ⟨U,q,rfl⟩ := List.mem_map.mp b
      exact physical_digon_from_chart1155 P n U ((h _).mpr q)

#print axioms physical_face_list_from_chart1155
#print axioms graph_digon_from_physical1155
end N1155
