import AWGNTenthAfterSevenPairTriangleTwoRegular
import AWGNTenthWeightedSevenOneGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)

def WeightedTenthAfterAllSeven {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
    (∀ D∈H,ω D=0) ∧ (∀ D∈F,0<ω D) ∧ H.length+F.length=k+5 ∧
    4≤H.length ∧ H.length≤6 ∧
    (¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
    ¬(H.length=4 ∧ HeavyConnected v H) ∧
    ¬(H.length=5 ∧ HeavyConnected v H) ∧
    ∃ y : Fin H.length→Fin 5→R,(∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j)) ∧
    ∃ u : Fin H.length→R,(∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
    ∃ (L : List (VectorBlock R 5)) (O : OriginData (fun i j=>y i j/u i) L)
      (C : IndexedRank (fun i j=>y i j/u i) O),
      O.flatten.Perm (List.finRange H.length) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+5=H.length ∧ 6≤H.length)

set_option maxHeartbeats 8000000 in
theorem tenth_diagonal_reduce_after_all_seven {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((((r+2)+1)+1)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((((r+r)+1)+1)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+3 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (((((((r+r)+1)+1)+1)+1)+1)+1)→R) (ω : CentroidBlock (((((((r+r)+1)+1)+1)+1)+1)+1)→R)
        (v : CentroidBlock (((((((r+r)+1)+1)+1)+1)+1)+1)→Fin (((((((r+2)+1)+1)+1)+1)+1)+1)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedTenthAfterAllSeven (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply tenth_diagonal_reduce_after_seven_pair_triangle_two_regular hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hi,dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp,old,old2,old3,old4⟩ := res
  by_cases hit : H.length=7
  · have hlens : countSites LL=H.length := by
      have E := fo.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at E
      exact E
    have height : countSites LL=7 := hlens.trans hit
    have hp B (bg : B∈LL) : 0<B.count := (Cnn B bg).nonempty
    have hs : ¬(CC.regularBlocks=[] ∧ CC.singularBlocks.length+5=countSites LL) := by
      intro p
      exact nsp ⟨p.1,(p.2.trans hlens),by omega⟩
    obtain ⟨sc,rg,A,B,listE,ab⟩ := AwgnFieldProjection.codim_five_remaining_seven_has_one_guard CC OOr hp height hs
      (fun p=>old ⟨hit,p⟩) (fun p=>old2 ⟨hit,p⟩) (fun p=>old3 ⟨hit,p⟩) (fun p=>old4 ⟨hit,p⟩)
    have sz : ∃ idx : Fin 2→Fin CC.singularBlocks.length,Function.Injective idx ∧
        ∃ rk : Fin 2→Nat, rk 0+rk 1=4 ∧ ∀ i,(CC.singularBlocks.get (idx i)).count=rk i+1 := by
      generalize CC.singularBlocks=S at listE ⊢
      subst S
      let rk : Fin 2→Nat := Fin.cases (A.count-1) (fun _=>B.count-1)
      have hA : 0<A.count := by rcases ab with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega
      have hB : 0<B.count := by rcases ab with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> omega
      have hr : rk 0+rk 1=4 := by
        change A.count-1+(B.count-1)=4
        rcases ab with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> omega
      refine ⟨(fun i=>i),(fun _ _ h=>h),rk,hr,?_⟩
      intro i
      refine Fin.cases (motive:=fun i=>(([A,B]).get i).count=rk i+1) ?_ ?_ i
      · change A.count=A.count-1+1;omega
      · intro j
        obtain rfl : j=(0:Fin 1) := Fin.ext (by change j.val=0;have H:=j.isLt;change j.val<1 at H;omega)
        change B.count=B.count-1+1;omega
    obtain ⟨idx,ii,rk,hrk,sizes⟩ := sz
    have keep : countSites C.keptBlocks=r+3 := by
      have M := full.length_eq
      rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at M
      have V := C.kept_summary.1
      omega
    have key : 2+F.length=r-2 := by omega
    have lb := weighted_tenth_seven_one_guard_lower C full reg ho keep Z hZ U hU Up K hk Ucap
      w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp rfl rfl y u up gram nonac CC fo Cnn OOr rg idx ii rk hrk sizes
    simpa only [key] using lb
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,(by omega),dep,c4,c5,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,nsp⟩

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
