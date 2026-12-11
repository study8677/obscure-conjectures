import AWGNActualSingularFamilyIndependentRegularFiveSevenResidual
import AWGNTenthRemainingTallInventory

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

structure FivePairsTwoRegularLabelsSevenResidual {m d : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) where
  A : Fin 5→Fin 2→CentroidBlock m
  D : Fin 2→CentroidBlock m
  am : ∀ i j,A i j∈base
  dm : ∀ i,D i∈base
  az : ∀ i j,ω (A i j)=0
  dz : ∀ i,ω (D i)=0
  ai : ∀ i,Function.Injective (A i)
  di : Function.Injective D
  ad : ∀ i j k,D i≠A j k
  aa : ∀ i j,i≠j→∀ a b,A i a≠A j b
  eo : ∀ i a,dot (v (A i 0)) (v (D a))=0
  ee : CoordinateIndependent (fun i=>v (A i 0))
  dd : CoordinateIndependent (fun a=>v (D a))
  dn : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0
  dp : ∀ i,0<dot (v (D i)) (v (D i))
  l : Fin 5→Fin 2→R
  lp : ∀ i j,0<l i j
  lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0)

set_option maxHeartbeats 7500000 in
theorem actual_fourteenth_five_pairs_two_regular_labelsSevenResidual {m d h : Nat}
    (base HH : List (CentroidBlock m)) (Hn : HH.Nodup) (HS : HH⊆base) (len : HH.length=h)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (hz : ∀ i∈HH,ω i=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin h→Fin 7→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 7)} {O₀ : OriginData (fun i j=>y i j/u i) L₀}
    (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (r0 : countSites C₀.regularBlocks=2) (three : C₀.singularCount=5)
    (pairs : ∀ B∈C₀.singularBlocks,B.count=2) :
    Nonempty (FivePairsTwoRegularLabelsSevenResidual base ω v) := by
  obtain ⟨D,dm,dz,A0,am0,az0,da0,DE0,dis0,ai0,orth0,l0,lp0,_,lz0,_,_,di,dind,dnonac⟩ :=
    actual_singular_family_local_tails_with_regular_fiveSevenResidual base HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO r0
  let S := C₀.singularBlocks
  have lens : S.length=5 := C₀.anchor_count.2.trans three
  let idx := fun i : Fin 5=>Fin.cast lens.symm i
  have eq i : (S.get (idx i)).count-1+1=2 := by rw [pairs _ (S.get_mem (idx i))]
  let I := fun i (j : Fin 2)=>Fin.cast (eq i).symm j
  let A := fun i j=>A0 (idx i) (I i j)
  let l := fun i j=>l0 (idx i) (I i j)
  have indi {i j : Fin 5} (h : idx i=idx j) : i=j := Fin.ext (congrArg (fun i : Fin S.length=>i.val) h)
  have Ai i : Function.Injective (A i) := fun a b h=>Fin.ext
    (congrArg (fun j : Fin ((S.get (idx i)).count-1+1)=>j.val) (ai0 (idx i) h))
  have dis i j (ne : i≠j) a b : A i a≠A j b := dis0 _ _ (fun h=>ne (indi h)) _ _
  have orth i j (ne : i≠j) : dot (v (A i 0)) (v (A j 0))=0 := orth0 _ _ (fun h=>ne (indi h)) _ _
  have lp i j : 0<l i j := lp0 _ _
  have lz i : coordinates (fun j=>v (A i j)) (l i)=(fun _=>0) := by
    funext j
    let s := fun q=>l0 (idx i) q*v (A0 (idx i) q) j
    change finSum (fun k : Fin 2=>s (Fin.cast (eq i).symm k))=0
    exact (cast_fin_sum (eq i).symm s).trans (congrFun (lz0 (idx i)) j)
  have gp i : 0<dot (v (A i 0)) (v (A i 0)) := by
    apply centroid_heavy_self_positive
    have P := mass _ (am0 (idx i) (I i 0))
    rwa [az0 _ _,AwgnFieldToolkit.zero_add] at P
  have ei : CoordinateIndependent (fun i : Fin 5=>v (A i 0)) :=
    AwgnFieldProjection.orthogonal_independent _ (fun i z=>by have H:=gp i;change dot (v (A i 0)) (v (A i 0))=0 at z;grind only) orth
  have dp i : 0<dot (v (D i)) (v (D i)) := by
    apply centroid_heavy_self_positive
    have P := mass _ (dm i)
    rwa [dz,AwgnFieldToolkit.zero_add] at P
  exact ⟨⟨A,D,(fun i j=>am0 (idx i) (I i j)),dm,(fun i j=>az0 (idx i) (I i j)),dz,Ai,di,
    (fun i j k=>da0 i (idx j) (I j k)),dis,(fun i a=>DE0 (idx i) (I i 0) a),ei,dind,dnonac,dp,l,lp,lz⟩⟩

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
