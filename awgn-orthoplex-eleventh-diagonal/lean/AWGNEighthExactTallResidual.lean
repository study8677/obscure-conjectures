import AWGNEighthAfterTriangleTwoRegularReduction
import AWGNEighthTallResidualCensus
import AWGNEighthFiveHeavyCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks codeGram Walk CoordinateIndependent)

theorem connected_of_full_single_block_scaled_gram {m d h : Nat}
    (X : Fin m→Fin d→R) (T : Fin m→Fin h→R) (u : Fin m→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (X i) (X j)=(u i*u j)*dot (T i) (T j))
    (A : VectorBlock R h) (O : OriginData T [A]) (fo : O.flatten.Perm (List.finRange m))
    (ac : ConnectedUnitBlock A) : ∀ i j,Walk (codeGram X) i j := by
  cases O with
  | cons ix hx tail =>
    cases tail
    have pf : (List.ofFn ix).Perm (List.finRange m) := by
      simpa only [OriginData.flatten,List.append_nil] using fo
    have ij := injective_ofFn_nodup ix (pf.symm.nodup (List.nodup_finRange _))
    have surj (i : Fin m) : ∃ a,ix a=i :=
      List.mem_ofFn.mp (pf.mem_iff.mpr (List.mem_finRange i))
    intro i j
    obtain ⟨a,rfl⟩ := surj i
    obtain ⟨b,rfl⟩ := surj j
    have E (t : Fin A.count) (w : Walk (codeGram A.vector) a t) :
        Walk (codeGram X) (ix a) (ix t) := by
      induction w with
      | zero => exact Walk.zero
      | @step c d w ne edge ih =>
        apply Walk.step ih (fun eq=>ne (ij _ _ eq))
        change dot (A.vector c) (A.vector d)<0 at edge
        change dot (X (ix c)) (X (ix d))<0
        rw [gram,←hx,←hx]
        have H := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (up (ix c)) (up (ix d)))
          (show 0< -(dot (A.vector c) (A.vector d)) by grind only)
        grind only
    exact E b (ac.conn a b)

set_option maxHeartbeats 4800000 in
theorem eighth_residual_height_at_least_six {m d : Nat}
    (v : CentroidBlock m→Fin d→R) (H : List (CentroidBlock m)) (hl : 5≤H.length)
    (hc : ¬(H.length=5 ∧ HeavyConnected v H))
    (y : Fin H.length→Fin 4→R) (u : Fin H.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j))
    {L : List (VectorBlock R 4)} {O : OriginData (fun i j=>y i j/u i) L}
    (C : IndexedRank (fun i j=>y i j/u i) O) (fo : O.flatten.Perm (List.finRange H.length))
    (conn : ∀ B∈L,ConnectedUnitBlock B) (ho : L.Pairwise orthogBlocks)
    (quad : ¬(H.length=5 ∧ ∃ A,C.singularBlocks=[A] ∧ A.count=4 ∧ countSites C.regularBlocks=1))
    (dual : ¬(H.length=5 ∧ ∃ A B,C.singularBlocks=[A,B] ∧ C.regularBlocks=[] ∧
        ((A.count=2 ∧ B.count=3) ∨ (A.count=3 ∧ B.count=2))))
    (sq : ¬(H.length=5 ∧ ∃ A B D,C.singularBlocks=[A,B] ∧ A.count=2 ∧ B.count=2 ∧ C.regularBlocks=[D] ∧ D.count=1))
    (p3 : ¬(H.length=5 ∧ ∃ A,C.singularBlocks=[A] ∧ A.count=2 ∧ countSites C.regularBlocks=3))
    (t2 : ¬(H.length=5 ∧ ∃ A,C.singularBlocks=[A] ∧ A.count=3 ∧ countSites C.regularBlocks=2)) :
    6≤H.length := by
  by_cases h5 : H.length=5
  · exfalso
    let T := fun i j=>y i j/u i
    have yE i : (fun j=>u i*T i j)=y i := by
      funext j
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=y i j) (show u i≠0 by have P:=up i;grind only)
      dsimp [T];grind only
    have G i j : dot (v (H.get i)) (v (H.get j))=(u i*u j)*dot (T i) (T j) := by
      rw [gram,←yE i,←yE j,dot_scale_left_real,dot_scale_right_real]
      grind only
    have ND (A : VectorBlock R 4) : L≠[A] := by
      intro e
      subst L
      apply hc
      exact ⟨h5,connected_of_full_single_block_scaled_gram (fun i=>v (H.get i)) T u up G A O fo (conn A (by simp))⟩
    have ct := (AwgnFieldProjection.origin_flatten_length O).symm.trans fo.length_eq
    rw [List.length_finRange,h5] at ct
    rcases AwgnFieldProjection.eighth_five_heavy_disconnected_census C ho
      (fun b hb=>(conn b hb).nonempty) ct ND with hs|hs|⟨A,aeq,ar⟩
    · exact sq ⟨h5,hs⟩
    · obtain ⟨A,B,e,r,t⟩ := hs
      exact dual ⟨h5,A,B,e,r,t.symm⟩
    · rcases ar with ⟨a4,r1⟩|⟨a3,r2⟩|⟨a2,r3⟩
      · exact quad ⟨h5,A,aeq,a4,r1⟩
      · exact t2 ⟨h5,A,aeq,a3,r2⟩
      · exact p3 ⟨h5,A,aeq,a2,r3⟩
  · omega

def WeightedEighthExactTallResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m),H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
    (∀ D∈H,ω D=0) ∧ (∀ D∈F,0<ω D) ∧ H.length+F.length=k+4 ∧
    6≤H.length ∧ H.length≤7 ∧
    (¬CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
    ∃ y : Fin H.length→Fin 4→R,(∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j)) ∧
    ∃ u : Fin H.length→R,(∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun a=>y i a/u i) (fun a=>y j a/u j)≤0) ∧
    ∃ (L : List (VectorBlock R 4)) (O : OriginData (fun i j=>y i j/u i) L)
      (C : IndexedRank (fun i j=>y i j/u i) O),
      O.flatten.Perm (List.finRange H.length) ∧ (∀ B∈L,ConnectedUnitBlock B) ∧
      L.Pairwise orthogBlocks ∧
      ((H.length=6 ∧ C.singularCount=3 ∧ C.regularBlocks=[] ∧ ∀ B∈C.singularBlocks,B.count=2) ∨
       (H.length=6 ∧ ∃ A B,C.singularBlocks=[A,B] ∧
         ((A.count=2 ∧ B.count=2 ∧ countSites C.regularBlocks=2) ∨
          (((A.count=2 ∧ B.count=3) ∨ (A.count=3 ∧ B.count=2)) ∧ countSites C.regularBlocks=1))) ∨
       (H.length=7 ∧ C.singularCount=3 ∧ ∃ D,C.regularBlocks=[D] ∧ D.count=1 ∧ ∀ B∈C.singularBlocks,B.count=2))

set_option maxHeartbeats 4500000 in
theorem eighth_reduce_to_exact_tall_shape {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (shape : WeightedEighthAfterTriangleTwoRegularShape base k ω v) :
    WeightedEighthExactTallResidual base k ω v := by
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,hl,hu,dep,h4,h5,y,gram,u,up,unit,nonac,L,O,C,fo,conn,ho,
    span,quad,dual,sq,p3,t2⟩ := shape
  have lo := eighth_residual_height_at_least_six v H hl h5 y u up gram C fo conn ho quad dual sq p3 t2
  have profile := AwgnFieldProjection.eighth_tall_residual_census C ho (fun B hm=>(conn B hm).nonempty) lo hu fo span
  have hi : H.length≤7 := by
    rcases profile with p|p|p
    all_goals have h := p.1;omega
  exact ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,L,O,C,fo,conn,ho,profile⟩

set_option maxHeartbeats 5000000 in
theorem eighth_diagonal_reduce_to_exact_tall_residual {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((((r+r)+1)+1)+1)+1)→Fin (((((r+2)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((((r+r)+1)+1)+1)+1)→Fin (((((r+2)+1)+1)+1)+1)→R)
      (Z : Nat→Fin (((((r+r)+1)+1)+1)+1)→Fin (((((r+2)+1)+1)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((((r+2)+1)+1)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((((r+r)+1)+1)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+2 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (((((r+r)+1)+1)+1)+1)→R) (ω : CentroidBlock (((((r+r)+1)+1)+1)+1)→R)
        (v : CentroidBlock (((((r+r)+1)+1)+1)+1)→Fin (((((r+2)+1)+1)+1)+1)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        WeightedEighthExactTallResidual (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eighth_diagonal_reduce_after_triangle_two_regular hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin shape
  exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs
    w ω v w0 wl vl mass fin (eighth_reduce_to_exact_tall_shape _ _ ω v shape)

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
