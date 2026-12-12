import GeometryCodeBridge
import PolygonTriangles

namespace A238822.EvenPolygonCount

open Lean.Grind A401089 A401089.ComplexPair A401089.RationalCauchy
open A238822.TriangleGeometry A238822.PolygonTriangles A238822.GeometryCodeBridge A238822Even

abbrev VertexTriple := ComplexPair Completion × ComplexPair Completion × ComplexPair Completion

def SameVertices (u v : VertexTriple) : Prop :=
  VertexPerm u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2

abbrev Code (k : Nat) := {p : Nat×Triple // p∈orientedCatalogue k}

def Represents {k : Nat} (P : Phase Completion ((2*k:Nat):Int))
    (p : Nat×Triple) (v : VertexTriple) : Prop :=
  ChordTriangle P (p.1:Int) (p.2.1:Int) (p.2.2.1:Int) (p.2.2.2:Int) v.1 v.2.1 v.2.2

theorem realization {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int)) (p : Code k) :
    ∃ v : VertexTriple, Represents P p.val v := by
  obtain ⟨_,_,_,_,a,c,d,h⟩ := (code_geometric_concrete hk P).1 p.property
  exact ⟨(a,c,d),h⟩

noncomputable def render {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int))
    (p : Code k) : VertexTriple := Classical.choose (realization hk P p)

theorem render_spec {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int)) (p : Code k) :
    Represents P p.val (render hk P p) := Classical.choose_spec (realization hk P p)

theorem render_polygon {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int)) (p : Code k) :
    let v := render hk P p
    PolygonTriangle P v.1 v.2.1 v.2.2 := by
  rcases p with ⟨⟨i,r,s,t⟩,hp⟩
  obtain ⟨_,par,pp,pr,_⟩ := (code_geometric_concrete hk P).1 hp
  unfold SameParity at pp
  unfold Proper at pr
  dsimp at par pp pr
  obtain ⟨r0,rB,s0,sB,t0,tB⟩ := pr
  exact chordTriangle_polygon P (by omega) (i:Int) (r:Int) (s:Int) (t:Int) _ _ _
    (render_spec hk P ⟨(i,r,s,t),hp⟩)
    ⟨by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega⟩ ⟨by omega,by omega,by omega⟩

theorem render_inj {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int)) (p q : Code k)
    (h : SameVertices (render hk P p) (render hk P q)) : p.val=q.val := by
  rcases p with ⟨⟨i,r,s,t⟩,hp⟩
  rcases q with ⟨⟨j,r',s',t'⟩,hq⟩
  obtain ⟨hi,_,_,pr,_⟩ := (code_geometric_concrete hk P).1 hp
  obtain ⟨hj,_,_,qr,_⟩ := (code_geometric_concrete hk P).1 hq
  unfold Proper at pr qr
  dsimp at hi hj pr qr
  obtain ⟨r0,rB,s0,sB,t0,tB⟩ := pr
  obtain ⟨r0',rB',s0',sB',t0',tB'⟩ := qr
  obtain ⟨e0,e1,e2,e3⟩ := code_injective P (by omega)
    (i:Int) (j:Int) (r:Int) (s:Int) (t:Int) (r':Int) (s':Int) (t':Int) _ _ _ _ _ _
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    (render_spec hk P ⟨(i,r,s,t),hp⟩) (render_spec hk P ⟨(j,r',s',t'),hq⟩) h
  change (i,r,s,t)=(j,r',s',t')
  exact Prod.ext (Int.ofNat_inj.mp e0) (Prod.ext (Int.ofNat_inj.mp e1) (Prod.ext (Int.ofNat_inj.mp e2) (Int.ofNat_inj.mp e3)))

theorem render_surject {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int))
    (v : VertexTriple) (h : PolygonTriangle P v.1 v.2.1 v.2.2) :
    ∃ p : Code k, SameVertices v (render hk P p) := by
  obtain ⟨i,r,s,t,ib,iB,⟨r0,rB,rp⟩,⟨s0,sB,sp⟩,⟨t0,tB,tp⟩,a,c,d,vp,tri⟩ :=
     canonical_exists P (by omega) (by omega) v.1 v.2.1 v.2.2 h
  let vcode : Nat×Triple := (i.toNat,r.toNat,s.toNat,t.toNat)
  have hI : (vcode.1:Int)=i := by dsimp [vcode]; omega
  have hR : (vcode.2.1:Int)=r := by dsimp [vcode]; omega
  have hS : (vcode.2.2.1:Int)=s := by dsimp [vcode]; omega
  have hT : (vcode.2.2.2:Int)=t := by dsimp [vcode]; omega
  have hcode : vcode∈orientedCatalogue k := by
    apply (code_geometric_concrete hk P).2
    unfold RealizedCode
    refine ⟨?_,?_,?_,?_,a,c,d,?_⟩
    · omega
    · dsimp [vcode]; omega
    · unfold SameParity; dsimp [vcode]; exact ⟨by omega,by omega⟩
    · unfold Proper; dsimp [vcode]; exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
    · rwa [hI,hR,hS,hT]
  let p : Code k := ⟨vcode,hcode⟩
  have hrep := render_spec hk P p
  unfold Represents at hrep
  change ChordTriangle P (vcode.1:Int) (vcode.2.1:Int) (vcode.2.2.1:Int) (vcode.2.2.2:Int) _ _ _ at hrep
  rw [hI,hR,hS,hT] at hrep
  obtain ⟨ea,ec,ed⟩ := chordTriangle_unique P (by omega) i r s t _ _ _ a c d hrep tri
  exact ⟨p,by unfold SameVertices; rwa [ea,ec,ed]⟩

theorem exact_number_even {k : Nat} (hk : 0<k) (P : Phase Completion ((2*k:Nat):Int)) :
    ∃ tris : List VertexTriple,
      tris.length = k*((2*k+1)^3-(18*k-5+exceptionalPenalty k)) ∧
      tris.Pairwise (fun a b => ¬SameVertices a b) ∧
      (∀ v ∈ tris, PolygonTriangle P v.1 v.2.1 v.2.2) ∧
      (∀ v : VertexTriple, PolygonTriangle P v.1 v.2.1 v.2.2 →
        ∃ w ∈ tris, SameVertices v w) := by
  let L := orientedCatalogue k
  refine ⟨L.attach.map (render hk P),?_,?_,?_,?_⟩
  · rw [List.length_map,List.length_attach]; exact oriented_count hk
  · apply List.pairwise_map.2
    have hd : (L.attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]; exact oriented_nodup k
    have hh := List.pairwise_map.1 hd
    exact hh.imp fun hne h => hne (render_inj hk P _ _ h)
  · intro v hv
    obtain ⟨p,_,rfl⟩ := List.mem_map.1 hv
    exact render_polygon hk P p
  · intro v hv
    obtain ⟨p,hp⟩ := render_surject hk P v hv
    exact ⟨render hk P p,List.mem_map.2 ⟨p,List.mem_attach _ _,rfl⟩,hp⟩

end A238822.EvenPolygonCount
