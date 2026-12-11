import AWGNTenthTwoPairsThreeRegularHistoryAbsorb
import AWGNThreeRegularSupportCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

/-- A single active weighted macro, with its exact probes and earlier calibrations retained. -/
structure ThreeGuardPreparedMacro {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K) (r : Fin 2) where
  a : Nat
  b : Nat
  h : Nat
  apos : 0<a
  bpos : 0<b
  pick : Fin b→Fin 3
  pi : Function.Injective pick
  sep : ∀ j,(∀ i,pick i≠j)→∀ i,dot (v (L.D j)) (v (L.D (pick i)))=0
  A : Fin a→CentroidBlock m
  ag : ∀ i,A i∈base
  ai : Function.Injective A
  dis : ∀ D,(∀ j,D≠L.A r j)→(∀ j,D≠L.D (pick j))→∀ i,D≠A i
  ρ : Nat→Nat
  ps : StrictSteps ρ
  E : Fin h→Fin (n+5)→R
  eInd : CoordinateIndependent E
  eW : ∀ i j,dot (P.W0 i) (E j)=0
  eFree : ∀ j,(∀ i,pick i≠j)→∀ i,dot (E i) (v (L.D j))=0
  known : ∀ x : Fin (n+5)→R,(∀ i,dot (E i) x=0)→
    dot (v (L.A r 0)) x=0 ∧ (∀ j,dot (v (L.D (pick j))) x=0)
  α : Nat→Fin a→R
  ap : ∀ t i,0<α t i
  am : ∀ t,finSum (α t)=1
  g : Nat→R
  gp : ∀ t,0<g t
  rate : ∀ i j,RealConverges (fun t=>s (ρ t)*s (ρ t)*zeroSelfDeficit (fun l=>Z (ρ t) (A l)) K i j*α t j/α t i) 0
  probe : ∀ t i,dot (E i) (orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t))
    (coordinates (fun j=>Z (ρ t) (A j)) (α t)))=0
  small : ∀ j,RealConverges (fun t=>g t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t))
    (coordinates (fun i=>Z (ρ t) (A i)) (α t)) j) 0
  sr : ∀ i,RealConverges (fun t=>s (ρ t)/(g t*α t i)) 0
  hist : ∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (ρ t)) (fun t=>α t i) (fun t=>α t j)
    (fun t=>centroidRawProfile (Z (ρ t) (A i))) (fun t=>centroidRawProfile (Z (ρ t) (A j)))) ∨
    (NestedDirectedSharpGauges (fun t=>s (ρ t)) (fun t=>α t i) (fun t=>α t j)
      (fun t=>K-dot (Z (ρ t) (A i)) (Z (ρ t) (A j))))
  Cal : Nat→Fin h→Fin a→R
  cL : ∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (P.W (ρ t))
    (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (Z (ρ t) (A l))) (Cal t i) j) (E i j)
  cRoom : ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*α t j))≤C

theorem fin_into_three_bound {b : Nat} (f : Fin b→Fin 3) (fi : Function.Injective f) : b≤3 := by
  by_cases p : b≤3
  · exact p
  · exfalso
    let a : Fin b := ⟨0,by omega⟩
    let d : Fin b := ⟨1,by omega⟩
    let e : Fin b := ⟨2,by omega⟩
    let g : Fin b := ⟨3,by omega⟩
    have u {i j : Fin b} (ne : i.val≠j.val) : (f i).val≠(f j).val :=
      fun h=>ne (congrArg Fin.val (fi (Fin.ext h)))
    have H₁ := u (i:=a) (j:=d) (by dsimp [a,d];omega)
    have H₂ := u (i:=a) (j:=e) (by dsimp [a,e];omega)
    have H₃ := u (i:=a) (j:=g) (by dsimp [a,g];omega)
    have H₄ := u (i:=d) (j:=e) (by dsimp [d,e];omega)
    have H₅ := u (i:=d) (j:=g) (by dsimp [d,g];omega)
    have H₆ := u (i:=e) (j:=g) (by dsimp [e,g];omega)
    have A := (f a).isLt
    have D := (f d).isLt
    have E := (f e).isLt
    have G := (f g).isLt
    omega

set_option maxHeartbeats 26500000 in
theorem TwoPairsThreeRegularDivergentPacket.finite_reblend_single {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠L.A j k) (df : ∀ i j,L.D i≠F j)
    (r : Fin 2) (other : 0<(P.pk (other_polar_label r)).weight)
    (fuel : Nat) (H : ThreeGuardPreparedMacro P r) (card : H.b+fuel=3) :
    let o' := other_polar_label r
    ∃ σ,StrictSteps σ ∧ ∃ a : Nat,0<a ∧ ∃ A : Fin a→CentroidBlock m,
      (∀ i,A i∈base) ∧ (∀ i j,L.A o' i≠A j) ∧ (∀ i j,F i≠A j) ∧
      ∃ θ : Nat→Fin a→R,(∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (2+f) (fun t=>Fin.cases (coordinates (fun j=>Z (σ t) (A j)) (θ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>Z (σ t) (L.A o' i)) ((P.pk o').α (σ t))) (fun i=>Z (σ t) (F i)))) := by
  intro o'
  obtain ⟨σ,ss,α,ap,am,rate,result⟩ := P.prepared_routes_history sp fg fi fa df r other
    H.pick H.sep H.A H.ag H.ai H.dis H.ρ H.ps H.α H.g H.gp H.ap H.am H.rate H.E H.known H.Cal
    H.probe H.small H.sr H.hist H.cL H.cRoom
  rcases result with done | ⟨Q,c,g,Cal,c0,cAct,old,sep,_,_,gp,gap,sr,hist,cRoom,cL,q0,xL,xG,rawRel⟩
  · exact ⟨σ,ss,H.a,H.apos,H.A,H.ag,
      (fun i j=>H.dis _ (L.aa _ _ (other_polar_label_ne _) i) (fun k=>Ne.symm (L.ad (H.pick k) o' i)) j),
      (fun i j=>H.dis _ (fa i r) (fun k=>Ne.symm (df (H.pick k) i)) j),α,ap,am,done⟩
  · let VG := fun i=>v (L.D i)
    have cZ : ∃ j,c j=0 := ⟨H.pick ⟨0,H.bpos⟩,old _⟩
    obtain ⟨bb,rr,_,bbp,_,take,unused,ti,_,_,cp,cz,cv,_,_,_,repr⟩ :=
      three_regular_polar_proper_support_census VG L.dd c c0 cAct cZ sep
    let nextPick : Fin (H.b+bb)→Fin 3 := Fin.addCases H.pick take
    have no i j : H.pick i≠take j := by
      intro e
      have P := cp j
      rw [←e,old] at P
      grind only
    have pi' : Function.Injective nextPick := fin_join_injective_disjoint H.pick take H.pi (fun i j e=>ti i j e) no
    have bound : H.b+bb≤3 := fin_into_three_bound nextPick pi'
    have less : fuel-bb<fuel := by omega
    have card' : H.b+bb+(fuel-bb)=3 := by omega
    have notOld i : ∀ j,H.pick j≠take i := fun j=>no j i
    have notNew j (free : ∀ i,nextPick i≠j) i : take i≠j := by
      intro h;exact free (Fin.natAdd H.b i) (by simpa only [nextPick,Fin.addCases_right] using h)
    have noLongerOld j (free : ∀ i,nextPick i≠j) i : H.pick i≠j := by
      intro h;exact free (Fin.castAdd bb i) (by simpa only [nextPick,Fin.addCases_left] using h)
    have sep' j (free : ∀ i,nextPick i≠j) i : dot (VG j) (VG (nextPick i))=0 := by
      refine Fin.addCases (motive:=fun i=>dot (VG j) (VG (nextPick i))=0) ?_ ?_ i
      · intro k;simpa only [VG,nextPick,Fin.addCases_left] using H.sep j (noLongerOld j free) k
      · intro k
        have z : c j=0 := by
          rcases cv j with ⟨l,hl⟩|⟨l,hl⟩
          · exact False.elim (notNew j free l hl.symm)
          · rw [hl];exact cz l
        simpa only [VG,nextPick,Fin.addCases_right] using sep j (take k) z (cp k)
    let B := fun i=>L.D (take i)
    let A' : Fin (H.a+bb)→CentroidBlock m := Fin.addCases H.A B
    have disB i j : B i≠H.A j := H.dis _ (L.ad (take i) r) (fun k e=>no k i (L.di e.symm)) j
    have ag' i : A' i∈base := Fin.addCases (motive:=fun i=>A' i∈base)
      (fun j=>by simpa only [A',Fin.addCases_left] using H.ag j)
      (fun j=>by simpa only [A',Fin.addCases_right,B] using L.dm (take j)) i
    have ai' : Function.Injective A' := fin_join_injective_disjoint H.A B H.ai (fun i j e=>ti i j (L.di e))
      (fun j i=>Ne.symm (disB i j))
    have dis' D (pair : ∀ i,D≠L.A r i) (used : ∀ i,D≠L.D (nextPick i)) i : D≠A' i :=
      Fin.addCases (motive:=fun i=>D≠A' i)
        (fun j=>by
          simp only [A',Fin.addCases_left]
          apply H.dis _ pair ?_ j
          intro k;simpa only [nextPick,Fin.addCases_left] using used (Fin.castAdd bb k))
        (fun j=>by simpa only [A',B,nextPick,Fin.addCases_right] using used (Fin.natAdd H.b j)) i
    let V := fun i=>VG (take i)
    let E' := joinVectors H.E V
    have vI : CoordinateIndependent V := independent_injective_owner_subframe _ L.dd take ti
    have ev i j : dot (H.E i) (V j)=0 := H.eFree (take j) (notOld j) i
    have ei' : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ H.eInd vI ev
    have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
    have nV i j : dot (P.W0 i) (V j)=0 := geom.2.1 _ (L.dm (take j)) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (L.dm (take j))) i
    have ew' i j : dot (P.W0 i) (E' j)=0 :=
      Fin.addCases (motive:=fun j=>dot (P.W0 i) (E' j)=0)
        (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using H.eW i j)
        (fun j=>by simpa only [E',joinVectors,Fin.addCases_right] using nV i j) j
    have free' j (free : ∀ i,nextPick i≠j) i : dot (E' i) (v (L.D j))=0 :=
      Fin.addCases (motive:=fun i=>dot (E' i) (v (L.D j))=0)
        (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using H.eFree j (noLongerOld j free) i)
        (fun i=>by simpa only [E',joinVectors,Fin.addCases_right,V,VG,nextPick] using
          (dot_comm _ _).trans (sep' j free (Fin.natAdd H.b i))) i
    have known' x (ort : ∀ i,dot (E' i) x=0) :
        dot (v (L.A r 0)) x=0 ∧ (∀ j,dot (v (L.D (nextPick j))) x=0) := by
      obtain ⟨Rr,Rg⟩ := H.known x (fun i=>by simpa only [E',joinVectors,Fin.addCases_left] using ort (Fin.castAdd bb i))
      refine ⟨Rr,fun j=>?_⟩
      exact Fin.addCases (motive:=fun j=>dot (v (L.D (nextPick j))) x=0)
        (fun i=>by simpa only [nextPick,Fin.addCases_left] using Rg i)
        (fun i=>by simpa only [nextPick,E',joinVectors,V,VG,Fin.addCases_right] using ort (Fin.natAdd H.h i)) j
    have repX j : -(coordinates VG c j)= -(coordinates V (fun i=>c (take i)) j) := congrArg (fun v : Fin (n+5)→R=> -(v j)) repr
    obtain ⟨J,θ,tp,tm,tr,probe,g',gp',small,sr',hist',Cal',CL',CR'⟩ :=
      P.absorb_history_support K0 sp σ ss H.A H.ag H.ai take (fun _ _ h=>ti _ _ h) disB H.E H.eInd H.eW ev
        α ap am g gp Cal Q (fun i=>c (take i)) cp gap sr hist cRoom cL q0
        (fun j=>by
          have H := xL j
          change RealConverges _ (-(coordinates VG c j)) at H
          rw [repX j] at H;exact H)
        (fun j=>by
          have H := xG j
          change RealConverges _ (-(coordinates VG c j)) at H
          rw [repX j] at H;exact H)
        (fun i=>rawRel (take i) (notOld i))
    let ρ' := fun t=>σ (t+J)
    have ps' : StrictSteps ρ' := fun t=>strict_steps_compose_sequences σ (fun j=>j+J) ss (fun j=>Nat.add_lt_add_right (Nat.lt_succ_self j) J) t
    let N : ThreeGuardPreparedMacro P r := ⟨H.a+bb,H.b+bb,H.h+bb,(by have h:=H.apos;omega),by omega,nextPick,pi',sep',
      A',ag',ai',dis',ρ',ps',E',ei',ew',free',known',θ,tp,tm,g',gp',tr,probe,small,sr',hist',Cal',CL',CR'⟩
    exact P.finite_reblend_single K0 sp fg fi fa df r other (fuel-bb) N card'
termination_by fuel
decreasing_by exact less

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
