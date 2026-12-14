import SeedExactChart1155
import NormalizedSeed1155

namespace N1155
open IntCap AwgnCompletion A359Topology Recovery1155
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

theorem inverse_physical_reflection1155 (z p : Point R) :
    physicalInv z true p=physical z true p := by
  change PointConj ((PointConj z).cmul p)=z.cmul (PointConj p)
  rw [conj_cmul,conj_invol]

theorem inverse_orbit_tag_recovered1155 (a : Point R) (u : a.normSq=1) (o : a.cpow 1155=Point.one)
    (n : (frame a).normSq≠0) (k : Nat) (f : Bool) :
    ∃ t : OrbitTag, (orbitHomeo a k f u n).symm.image (data a).inside=orbitFaces a u n t := by
  let m := k%1155
  have mb : m<1155 := by dsimp [m];omega
  have am : a.cpow k=a.cpow m := (pow_mod_period a o k).symm
  cases f
  · let t : OrbitTag := (⟨(1155-m)%1155,by omega⟩,false)
    refine ⟨t,?_⟩
    have eq : a.cpow (phaseIndex t)=PointConj (a.cpow k) := by
      change a.cpow ((1155-m)%1155)=_
      rw [pow_mod_period a o (1155-m),am,conj_pow_period a u o m (by omega)]
    let T := orbitHomeo a k false u n
    let U := orbitHomeo a (phaseIndex t) t.2 u n
    have vu (p : Point R) : U.to p=T.inv p := by
      change chart a (physical (a.cpow (phaseIndex t)) false (chartBack a p))=
        chart a (physicalInv (a.cpow k) false (chartBack a p))
      rw [eq]
      rfl
    have iv (p : Point R) : U.inv p=T.to p := by rw [←U.it (T.to p),vu,T.it]
    funext p
    change (data a).inside (T.to p)=(data a).inside (U.inv p)
    rw [iv]
  · let t : OrbitTag := (⟨(m+1155-22)%1155,by omega⟩,true)
    refine ⟨t,?_⟩
    have ix : phaseIndex t%1155=m := by change (((m+1155-22)%1155)+22)%1155=m;omega
    have eq : a.cpow (phaseIndex t)=a.cpow k := by rw [←pow_mod_period a o (phaseIndex t),ix,am]
    let T := orbitHomeo a k true u n
    let U := orbitHomeo a (phaseIndex t) t.2 u n
    have vu (p : Point R) : U.to p=T.inv p := by
      change chart a (physical (a.cpow (phaseIndex t)) true (chartBack a p))=
        chart a (physicalInv (a.cpow k) true (chartBack a p))
      rw [eq,inverse_physical_reflection1155]
    have iv (p : Point R) : U.inv p=T.to p := by rw [←U.it (T.to p),vu,T.it]
    funext p
    change (data a).inside (T.to p)=(data a).inside (U.inv p)
    rw [iv]

theorem exact_count_1155_from_arithmetic (rows : AllShellArithmetic1155) :
    ∃ a : Point R, a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k,0<k→k<1155→a.cpow k≠Point.one) ∧
      ∃ F : OrbitTag→PlaneSet, Function.Injective F ∧ ∀ G, GraphDigon a G ↔ ∃ t,F t=G := by
  obtain ⟨t,l,u,unit,ord,prim⟩ := primitive_regular_witness
  let a := steer (denomT:R) t
  let P := A359AllOrder.Polygon.mk a unit ord (faithful_of_primitive1155 a unit prim)
  have H := seedBox_from_parameter t l u
  have hc := data_admissible a H
  have clear (v : Point R) : (data a).insideClosed v→¬ OtherOnChart a v := cap_clear_chart t l u unit ord v
  have n : (frame a).normSq≠0 := frame_ne_zero a hc
  have seed := seed_graph_digon t l u unit ord
  refine ⟨a,unit,ord,prim,orbitFaces a unit n,orbitFaces_injective a unit ord hc clear,?_⟩
  intro G
  constructor
  · intro dg
    obtain ⟨k,f,⟨W⟩⟩ := chartDigon_is_seed_pair1155 rows P n H G dg
    let T := orbitHomeo a k f unit n
    have E : T.image G=(data a).inside :=
      seed_pair_unique_face1155 a H hc clear _ (orbitDigon a unit ord n k f G dg).1 W
    obtain ⟨t,eq⟩ := inverse_orbit_tag_recovered1155 a unit ord n k f
    have Q := congrArg T.symm.image E
    rw [T.undo,eq] at Q
    exact ⟨t,Q.symm⟩
  · rintro ⟨i,rfl⟩
    exact orbitDigon a unit ord n (phaseIndex i) i.2 _ seed

#print axioms exact_count_1155_from_arithmetic
end N1155
