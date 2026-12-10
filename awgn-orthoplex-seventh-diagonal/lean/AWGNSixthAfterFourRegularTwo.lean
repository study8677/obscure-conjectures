import AWGNSixthAfterThreeHeavy
import AWGNWeightedFourHeavyRegularTwo

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock
  orthogBlocks swapPivot swap_self)

/-- Four-heavy cases still requiring an energy argument after the
regular-two branch. The unit model and its actual Gram are retained. -/
def FourHeavyCoreShape {m d : Nat} (v : CentroidBlock m→Fin d→R)
    (HH : List (CentroidBlock m)) (four : HH.length=4) : Prop :=
  let I : Fin 4→CentroidBlock m := fun i=>HH.get (Fin.cast four.symm i)
  ∃ y : Fin 4→Fin 3→R, (∀ i j,dot (v (I i)) (v (I j))=dot (y i) (y j)) ∧
  ∃ u : Fin 4→R, (∀ i,0<u i) ∧
    (∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1) ∧
    (∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0) ∧
  ∃ (L : List (VectorBlock R 3)) (O : OriginData (fun i j=>y i j/u i) L)
    (C : IndexedRank (fun i j=>y i j/u i) O),
    O.flatten.Perm (List.finRange 4) ∧ (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧
      ((C.singularCount=2 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
       (C.singularCount=1 ∧ ∃ A,C.singularBlocks=[A] ∧ A.count=3 ∧
         ∃ B,C.regularBlocks=[B] ∧ B.count=1))

def WeightedSixthAfterRegularTwoResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧ F⊆base ∧
      (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧ H.length+F.length=k+3 ∧
      4≤H.length ∧ H.length≤6 ∧ (¬AwgnFieldProjection.CoordinateIndependent (fun i : Fin H.length=>v (H.get i))) ∧
      (5≤H.length ∨ ∃ four:H.length=4, FourHeavyCoreShape v H four)

private theorem four_finite_count {r f : Nat} (hr : 5≤r) (h : 4+f=(r-2)+3) : f=(r-2)-1 := by omega

theorem sixth_diagonal_reduce_past_four_regular_two {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R)
      (Z : Nat→Fin (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (((r+2)+1)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (((r+r)+1)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
        C.singularCount=r+1 → C.regularBlocks=[] →
      (∀ b∈C.singularBlocks,b.count=2) →
      ∀ (w : Nat→CentroidBlock (((r+r)+1)+1)→R) (ω : CentroidBlock (((r+r)+1)+1)→R)
        (v : CentroidBlock (((r+r)+1)+1)→Fin (((r+2)+1)+1)→R),
        (∀ t B,0≤w t B) → (∀ B∈centroidBlocks C,0≤ω B) →
        (∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B)) →
        (∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*U t*B.center Z t j) (v B j)) →
        (∀ B∈centroidBlocks C,ω B+coordSize (v B)=1) →
        (∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>U t*B.center Z t j) (v B j/ω B)) →
        WeightedSixthAfterRegularTwoResidual (centroidBlocks C) (r-2) ω v →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply sixth_diagonal_reduce_past_three_heavy hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,noConn⟩ := res
  have forward (co : 5≤H.length ∨ ∃ four:H.length=4,FourHeavyCoreShape v H four) :=
    remaining V Y T hT ht uu cu vu vo hY L O C full ho conn rank reg pairs w ω v w0 ω0 hw hv mass finite
      ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,hl,hu,dep,co⟩
  by_cases four : H.length=4
  · have cnt := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
    have Kc := C.kept_summary.1
    have KC : countSites C.keptBlocks=r+1 := by omega
    obtain ⟨y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,rtype⟩ :=
      actual_four_heavy_unit_geometry C full reg ho KC Y hY T hT ht K cu w ω v w0 hw hv mass H Hn HS hz
        four (fun h=>noConn ⟨four,h⟩)
    rcases rtype with z|⟨sn,A,SA,z⟩
    · exact forward (Or.inr ⟨four,y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,Or.inl z⟩)
    · rcases z with ⟨a3,B,SB,b1⟩|⟨a2,Q⟩
      · exact forward (Or.inr ⟨four,y,g,u,up,unit,nonac,L0,O0,C0,OC,cn,OO,Or.inr ⟨sn,A,SA,a3,B,SB,b1⟩⟩)
      · have rg2 : countSites C0.regularBlocks=2 := by
          rcases Q with ⟨B,SB,b2⟩|⟨B,D,SR,b1,d1⟩
          · simp [SB,countSites,b2]
          · simp [SR,countSites,b1,d1]
        have lens' : F.length=(r-2)-1 := by
          have J : 4+F.length=(r-2)+3 := by simpa only [four] using lens
          exact four_finite_count hr J
        have natEq : ((r-2)-1)+1=r-2 := by omega
        have H := weighted_four_heavy_two_regular_lower C full reg ho KC Y hY T hT ht K hk cu w ω v w0 hw hv
          mass finite φ hφ0 hφ1 H F Hn Fn HS FS hz fp four lens' y u up g unit nonac C0 OC OO A SA a2 rg2
        simpa only [natEq] using H
  · exact forward (Or.inl (by omega))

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
