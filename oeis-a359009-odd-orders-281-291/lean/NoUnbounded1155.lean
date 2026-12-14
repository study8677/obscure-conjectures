import TwoSupports1155

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem polygon_centered_carrier_unique {n} (P : Polygon n)
    (A B : Carrier) (a : A∈P.carriers) (b : B∈P.carriers)
    (za : A.center=⟨0,0⟩) (zb : B.center=⟨0,0⟩) : A=B := by
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff A).mp a
  obtain ⟨k,l,kl,rfl⟩ := (P.carriers_iff B).mp b
  have RA := diameterCarrier_centered_rsq (P.vert i) (P.vert j)
    (fun h=>ij (P.vert_injective h)) (P.vert_unit i) za
  have RB := diameterCarrier_centered_rsq (P.vert k) (P.vert l)
    (fun h=>kl (P.vert_injective h)) (P.vert_unit k) zb
  exact Carrier.ext_fields (za.trans zb.symm) (RA.trans RB.symm)

theorem all_physical_digons_bounded1155 (P : Polygon 1155)
    (w : Point R) (wa : away P.carriers w)
    (digon : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ B : R, ∀ q, ConnectedComponent (away P.carriers) w q →
      -B<q.x ∧ q.x<B ∧ -B<q.y ∧ q.y<B := by
  classical
  apply Classical.byContradiction
  intro h
  let v : Fin 1155 := 1
  let u : Fin 1155 := 2
  have first : P.vert (0 : Fin 1155)=Point.one := rfl
  have vn : P.vert v≠Point.one := fun e=> (by decide : v≠(0 : Fin 1155))
    (P.vert_injective (e.trans first.symm))
  have un : P.vert u≠Point.one := fun e=> (by decide : u≠(0 : Fin 1155))
    (P.vert_injective (e.trans first.symm))
  have vu : P.vert v≠P.vert u := fun e=> (by decide : v≠u) (P.vert_injective e)
  exact no_unbounded_digon_given_arrangement P.carriers P.marks w wa
    (fun a ha=>(inside_outside_drawn1155 P a ha).1)
    (fun a ha=>(inside_outside_drawn1155 P a ha).2)
    (polygon_centered_carrier_unique P)
    (P.vert v) (P.vert u) (P.rotation v) (P.rotation u) vn un vu digon h

#print axioms all_physical_digons_bounded1155
end A359AllOrder

namespace A359AllOrder
open Lean.Grind IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

theorem polygon_third_index {n : Nat} (h : 3≤n) (i j : Fin n) :
    ∃ k : Fin n, i≠k ∧ j≠k := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have ab : a≠b := by intro z; have q := congrArg Fin.val z; change 0=1 at q; omega
  have ac : a≠c := by intro z; have q := congrArg Fin.val z; change 0=2 at q; omega
  have bc : b≠c := by intro z; have q := congrArg Fin.val z; change 1=2 at q; omega
  by_cases ia : i=a
  · subst i
    by_cases jb : j=b
    · exact ⟨c,ac,by simpa only [jb] using bc⟩
    · exact ⟨b,ab,jb⟩
  · by_cases ja : j=a
    · subst j
      by_cases ib : i=b
      · exact ⟨c,by simpa only [ib] using bc,ac⟩
      · exact ⟨b,ib,ab⟩
    · exact ⟨a,ia,ja⟩

theorem polygon_crosses_each_carrier {n : Nat} (h : 3≤n) (P : Polygon n)
    (a : Carrier) (am : a∈P.carriers) :
    (∃ q,drawn P.carriers q ∧ insideCarrier a q) ∧
    (∃ q,drawn P.carriers q ∧ outsideCarrier a q) := by
  obtain ⟨i,j,ij,rfl⟩ := (P.carriers_iff a).mp am
  obtain ⟨k,ik,jk⟩ := polygon_third_index h i j
  have ne₁ := fun e => ij (P.vert_injective e)
  have ne₂ := fun e => ik (P.vert_injective e)
  have ne₃ := fun e => jk (P.vert_injective e)
  obtain ⟨⟨p,pb,pa⟩,⟨q,qb,qa⟩⟩ :=
    diameter_of_third_vertex_crosses (P.vert i) (P.vert j) (P.vert k)
      (P.vert_unit i) (P.vert_unit j) (P.vert_unit k) ne₁ ne₂ ne₃
  have bm : P.chord i k ik∈P.carriers := (P.carriers_iff _).mpr ⟨i,k,ik,rfl⟩
  exact ⟨⟨p,⟨P.chord i k ik,bm,pb⟩,pa⟩,⟨q,⟨P.chord i k ik,bm,qb⟩,qa⟩⟩

theorem polygon_all_digons_bounded {n : Nat} (h : 3≤n) (P : Polygon n)
    (w : Point R) (wa : away P.carriers w)
    (digon : twoBoundaryEdges (regularBoundary P.carriers P.marks w)) :
    ∃ B : R, ∀ q, ConnectedComponent (away P.carriers) w q →
      -B<q.x ∧ q.x<B ∧ -B<q.y ∧ q.y<B := by
  classical
  apply Classical.byContradiction
  intro H
  let z : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  let u : Fin n := ⟨2,by omega⟩
  have first : P.vert z=Point.one := rfl
  have vz : v≠z := by intro e; have q := congrArg Fin.val e; change 1=0 at q; omega
  have uz : u≠z := by intro e; have q := congrArg Fin.val e; change 2=0 at q; omega
  have vu : v≠u := by intro e; have q := congrArg Fin.val e; change 1=2 at q; omega
  have vn : P.vert v≠Point.one := fun e=>vz (P.vert_injective (e.trans first.symm))
  have un : P.vert u≠Point.one := fun e=>uz (P.vert_injective (e.trans first.symm))
  exact no_unbounded_digon_given_arrangement P.carriers P.marks w wa
    (fun a ha=>(polygon_crosses_each_carrier h P a ha).1)
    (fun a ha=>(polygon_crosses_each_carrier h P a ha).2)
    (polygon_centered_carrier_unique P)
    (P.vert v) (P.vert u) (P.rotation v) (P.rotation u) vn un (fun e=>vu (P.vert_injective e)) digon H

#print axioms polygon_all_digons_bounded
end A359AllOrder
