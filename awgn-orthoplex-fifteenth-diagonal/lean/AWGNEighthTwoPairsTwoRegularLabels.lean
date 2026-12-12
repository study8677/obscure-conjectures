import AWGNActualSingularFamilyIndependentRegular

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks countSites)
open AwgnFieldToolkit (mul_pos div_mul_cancel)

private theorem opposite_from_two_weights {d : Nat} (p q : Fin d→R) (l : Fin 2→R)
    (lp : ∀ i,0<l i) (hz : coordinates (fun i=>Fin.cases p (fun _=>q) i) l=(fun _=>0))
    (sp : 0<dot p p) :
    dot q p<0 ∧ ∃ c:R,0<c ∧ ∀ j,q j= -(c*p j) := by
  let c := l 0/l 1
  have cp : 0<c := (dual_positive_quantities_nonzero _ _ (lp 0) (lp 1)).2.2.2
  have rel j : q j= -(c*p j) := by
    have E := congrFun hz j
    unfold coordinates at E
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at E
    change l 0*p j+l 1*q j=0 at E
    have N : l 1≠0 := by have H:=lp 1;grind only
    have F := div_mul_cancel (a:=l 0) N
    have V := div_mul_cancel (a:=(1:R)) N
    dsimp only [c]
    have Q := congrArg (fun x:R=>x*(1/l 1)) E
    grind only
  have E : q=(fun j=>(-c)*p j) := by funext j;rw [rel];grind only
  refine ⟨?_,c,cp,rel⟩
  rw [E,dot_scale_left_real]
  have H := mul_pos cp sp
  grind only

set_option maxHeartbeats 3400000 in
theorem eighth_two_pairs_two_regular_labels {m d : Nat}
    (base H : List (CentroidBlock m)) (Hn : H.Nodup) (HS : H⊆base)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (hz : ∀ D∈H,ω D=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin H.length→Fin 4→R) (u : Fin H.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 4)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange H.length)) (conn : ∀ D∈L0,ConnectedUnitBlock D)
    (OO : L0.Pairwise orthogBlocks) (P Q : VectorBlock R 4)
    (sing : C0.singularBlocks=[P,Q]) (p2 : P.count=2) (q2 : Q.count=2)
    (reg : countSites C0.regularBlocks=2) :
    ∃ (A : Fin 2→Fin 2→CentroidBlock m) (D : Fin 2→CentroidBlock m),
      (∀ i j,A i j∈base) ∧ (∀ k,D k∈base) ∧
      (∀ i j,ω (A i j)=0) ∧ (∀ k,ω (D k)=0) ∧
      (∀ i,Function.Injective (A i)) ∧ (∀ i j,i≠j→∀ a b,A i a≠A j b) ∧
      Function.Injective D ∧ (∀ k i j,D k≠A i j) ∧
      (∀ i j,i≠j→∀ a b,dot (v (A i a)) (v (A j b))=0) ∧
      (∀ i j k,dot (v (A i j)) (v (D k))=0) ∧
      CoordinateIndependent (fun k=>v (D k)) ∧
      (∀ i j,i≠j→dot (v (D i)) (v (D j))≤0) ∧
      (∀ i,dot (v (A i 1)) (v (A i 0))<0 ∧
        ∃ c:R,0<c ∧ ∀ j,v (A i 1) j= -(c*v (A i 0) j)) ∧
      (∃ l : Fin 2→Fin 2→R,(∀ i j,0<l i j) ∧
        (∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))) := by
  let S := C0.singularBlocks
  have hS : S.length=2 := by simp [S,sing]
  let e : Fin 2→Fin S.length := Fin.cast hS.symm
  have ei : Function.Injective e := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin S.length=>k.val) h)
  have size (i : Fin 2) : (S.get (e i)).count=2 := by
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · let g := fun L : List (VectorBlock R 4)=>L[0]?.map VectorBlock.count
      have C : (S.get (e 0)).count=(g S).getD 0 := by
        dsimp [g]; have H : (e 0).val=0 := rfl
        simp [List.getElem?_eq_getElem (show 0<S.length by omega),e]
      rw [C,show S=[P,Q] from sing]
      simp [g,p2]
    · let g := fun L : List (VectorBlock R 4)=>L[1]?.map VectorBlock.count
      have C : (S.get (e 1)).count=(g S).getD 0 := by
        dsimp [g]; have H : (e 1).val=1 := rfl
        simp [List.getElem?_eq_getElem (show 1<S.length by omega),e]
      rw [C,show S=[P,Q] from sing]
      simp [g,q2]
  obtain ⟨D,Db,Dz,B,Bb,Bz,Dn,Do,Bn,Bi,Bo,l,lp,lm,lz,aff,tail,Di,DI,off⟩ :=
    actual_singular_family_local_tails_with_regular_four base H Hn HS rfl ω v hz mass y u up gram nonac C0 OC conn OO reg
  have c (i : Fin 2) : (S.get (e i)).count-1+1=2 := by rw [size]
  let a := fun (i j : Fin 2)=>Fin.cast (c i).symm j
  let A := fun i j=>B (e i) (a i j)
  have hpair i : dot (v (A i 1)) (v (A i 0))<0 ∧
      ∃ c:R,0<c ∧ ∀ j,v (A i 1) j= -(c*v (A i 0) j) := by
    have pos : 0<dot (v (A i 0)) (v (A i 0)) := by
      apply centroid_heavy_self_positive
      have M := mass _ (Bb (e i) (a i 0))
      rwa [Bz,AwgnFieldToolkit.zero_add] at M
    have C : (fun j : Fin 2=>Fin.cases (v (A i 0)) (fun _=>v (A i 1)) j)=(fun j=>v (A i j)) := by
      funext j
      have J : j=0 ∨ j=1 := by omega
      rcases J with rfl|rfl <;> rfl
    apply opposite_from_two_weights _ _ (fun j=>l (e i) (a i j)) (fun j=>lp _ _) _ pos
    rw [C]
    funext j
    let f := fun k=>l (e i) k*v (B (e i) k) j
    change finSum (fun k : Fin 2=>f (Fin.cast (c i).symm k))=0
    exact (cast_fin_sum (c i).symm f).trans (congrFun (lz (e i)) j)
  refine ⟨A,D,fun i j=>Bb _ _,Db,fun i j=>Bz _ _,Dz,?_,?_,Di,
    fun k i j=>Dn _ _ _, ?_,fun i j k=>Do _ _ _,DI,off,hpair,⟨fun i j=>l (e i) (a i j),fun i j=>lp _ _,?_⟩⟩
  · intro i j k h
    exact Fin.ext (congrArg (fun k : Fin ((S.get (e i)).count-1+1)=>k.val) (Bi (e i) h))
  · exact fun i j ne a b=>Bn _ _ (fun h=>ne (ei h)) _ _
  · exact fun i j ne a b=>Bo _ _ (fun h=>ne (ei h)) _ _
  · intro i
    funext j
    let f := fun k=>l (e i) k*v (B (e i) k) j
    change finSum (fun k : Fin 2=>f (Fin.cast (c i).symm k))=0
    exact (cast_fin_sum (c i).symm f).trans (congrFun (lz (e i)) j)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
