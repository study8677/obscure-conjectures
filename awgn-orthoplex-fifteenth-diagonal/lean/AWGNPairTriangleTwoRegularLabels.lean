import AWGNActualSingularFamilyIndependentRegularFive
import AWGNTwoSimplexesTwoRegularRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks countSites VectorBlock joinVectors)

abbrev pairTriangleArity : Fin 2→Nat := Fin.cases 2 (fun _=>3)

def pairTriangleTail : Fin 3→Sigma (fun i : Fin 2=>Fin (pairTriangleArity i)) :=
  Fin.cases ⟨0,(1:Fin 2)⟩ (fun i=>⟨1,i.succ⟩)

structure PairTriangleTwoRegularLabels {m d : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) where
  A : (i : Fin 2)→Fin (pairTriangleArity i)→CentroidBlock m
  D : Fin 2→CentroidBlock m
  am : ∀ i j,A i j∈base
  dm : ∀ i,D i∈base
  az : ∀ i j,ω (A i j)=0
  dz : ∀ i,ω (D i)=0
  ai : ∀ i,Function.Injective (A i)
  di : Function.Injective D
  ad : ∀ i j k,D i≠A j k
  aa : ∀ i j,i≠j→∀ a b,A i a≠A j b
  eo : ∀ i a k,dot (v (A i a)) (v (D k))=0
  ei : CoordinateIndependent (fun i=>v (A (pairTriangleTail i).1 (pairTriangleTail i).2))
  dd : CoordinateIndependent (fun a=>v (D a))
  dn : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0
  l : (i : Fin 2)→Fin (pairTriangleArity i)→R
  lp : ∀ i j,0<l i j
  lm : ∀ i,finSum (l i)=1
  lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0)
  aff : ∀ i (c : Fin (pairTriangleArity i)→R),finSum c=0→
    coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0

set_option maxHeartbeats 20000000 in
theorem actual_pair_triangle_two_regular_labels {m d h : Nat}
    (base HH : List (CentroidBlock m)) (Hn : HH.Nodup) (HS : HH⊆base) (len : HH.length=h)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (hz : ∀ i∈HH,ω i=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin h→Fin 5→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 5)} {O₀ : OriginData (fun i j=>y i j/u i) L₀}
    (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (r0 : countSites C₀.regularBlocks=2)
    (idx : Fin 2→Fin C₀.singularBlocks.length) (ii : Function.Injective idx)
    (sizes : ∀ i,(C₀.singularBlocks.get (idx i)).count=pairTriangleArity i) :
    Nonempty (PairTriangleTwoRegularLabels base ω v) := by
  obtain ⟨D,dm,dz,A0,am0,az0,da0,DE0,dis0,ai0,orth0,l0,lp0,lm0,lz0,aff0,ind0,di,dind,dnonac⟩ :=
    actual_singular_family_local_tails_with_regular_five base HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO r0
  let S := C₀.singularBlocks
  have arPos i : 0<pairTriangleArity i := Fin.cases (motive:=fun k=>0<pairTriangleArity k) (by decide) (fun _=>Nat.zero_lt_succ _) i
  have eq i : (S.get (idx i)).count-1+1=pairTriangleArity i := by
    rw [sizes i];exact Nat.sub_add_cancel (arPos i)
  let I := fun i (j : Fin (pairTriangleArity i))=>Fin.cast (eq i).symm j
  let A := fun i j=>A0 (idx i) (I i j)
  let l := fun i j=>l0 (idx i) (I i j)
  have Ai i : Function.Injective (A i) := fun a b h=>Fin.ext
    (congrArg (fun j : Fin ((S.get (idx i)).count-1+1)=>j.val) (ai0 (idx i) h))
  have dis i j (ne : i≠j) a b : A i a≠A j b := dis0 _ _ (fun h=>ne (ii h)) _ _
  have lp i j : 0<l i j := lp0 _ _
  have lm i : finSum (l i)=1 := (cast_fin_sum (eq i).symm _).trans (lm0 _)
  have lz i : coordinates (fun j=>v (A i j)) (l i)=(fun _=>0) := by
    funext j
    let t := fun q=>l0 (idx i) q*v (A0 (idx i) q) j
    change finSum (fun k : Fin (pairTriangleArity i)=>t (Fin.cast (eq i).symm k))=0
    exact (cast_fin_sum (eq i).symm t).trans (congrFun (lz0 (idx i)) j)
  have aff i (c : Fin (pairTriangleArity i)→R) (cm : finSum c=0)
      (cv : coordinates (fun j=>v (A i j)) c=(fun _=>0)) : ∀ j,c j=0 := by
    let b := fun k=>c (Fin.cast (eq i) k)
    have b0 : finSum b=0 := (cast_fin_sum (eq i) c).trans cm
    have v0 : coordinates (fun j=>v (A0 (idx i) j)) b=(fun _=>0) := by
      funext t
      have e : (fun j=>b j*v (A0 (idx i) j) t)=(fun j=>c (Fin.cast (eq i) j)*v (A i (Fin.cast (eq i) j)) t) := by
        funext j
        simp only [b,A,I,Fin.cast_cast,Fin.cast_refl,id]
      change finSum _=0
      rw [e]
      exact (cast_fin_sum (eq i) (fun j=>c j*v (A i j) t)).trans (congrFun cv t)
    intro j
    have out := aff0 (idx i) b b0 v0 (I i j)
    simpa only [b,I,Fin.cast_cast,Fin.cast_refl,id] using out
  have pos : 0<dot (v (A 0 (1:Fin 2))) (v (A 0 (1:Fin 2))) := by
    apply centroid_heavy_self_positive
    have P := mass _ (am0 (idx 0) (I 0 (1:Fin 2)))
    rwa [az0 _ _,AwgnFieldToolkit.zero_add] at P
  let V0 : Fin 1→Fin d→R := fun _=>v (A 0 (1:Fin 2))
  let V1 : Fin 2→Fin d→R := fun j=>v (A 1 j.succ)
  have e1 : (S.get (idx 1)).count-1=2 := by rw [sizes 1];decide
  have vi : CoordinateIndependent V1 := by
    have E : (fun j : Fin 2=>v (A0 (idx 1) (Fin.cast e1.symm j).succ))=V1 := by
      funext j
      change v (A0 (idx 1) (Fin.cast e1.symm j).succ)=v (A0 (idx 1) (I 1 j.succ))
      congr 2
    rw [←E]
    exact independent_rows_cast e1.symm _ (ind0 (idx 1))
  have o1 t : dot (v (A 0 (1:Fin 2))) (V1 t)=0 := orth0 _ _ (fun h=>by have E:=ii h;exact (show (0:Fin 2)≠1 by decide) E) _ _
  have vi2 : CoordinateIndependent (Fin.cases (v (A 0 (1:Fin 2))) V1) :=
    independent_orthogonal_cons (v (A 0 (1:Fin 2))) V1 pos vi o1
  have pickEq : (fun i=>v (A (pairTriangleTail i).1 (pairTriangleTail i).2))=Fin.cases (v (A 0 (1:Fin 2))) V1 :=
    funext (fun i=>Fin.cases (motive:=fun i=>v (A (pairTriangleTail i).1 (pairTriangleTail i).2)=
      Fin.cases (v (A 0 (1:Fin 2))) V1 i) rfl (fun _=>rfl) i)
  exact ⟨⟨A,D,(fun i j=>am0 (idx i) (I i j)),dm,(fun i j=>az0 (idx i) (I i j)),dz,Ai,di,
    (fun i j k=>da0 i (idx j) (I j k)),dis,(fun i a k=>DE0 (idx i) (I i a) k),
    (pickEq.symm ▸ vi2),dind,dnonac,l,lp,lm,lz,aff⟩⟩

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
