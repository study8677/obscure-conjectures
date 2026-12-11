import AWGNFourteenthSecondaryOpposedSupportRoutesSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FourteenthVariableSimplexFrameSevenResidual.rebase {m n q : Nat} {k : Fin q→Nat}
    {good : CentroidBlock m→Prop} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {A : (i : Fin q)→Fin (k i+1)→CentroidBlock m} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {l : (i : Fin q)→Fin (k i+1)→R}
    (P : FourteenthVariableSimplexFrameSevenResidual good Z s K A ω v l) (σ : Nat→Nat) (ss : StrictSteps σ) :
    FourteenthVariableSimplexFrameSevenResidual good (fun t=>Z (σ t)) (fun t=>s (σ t)) K A ω v l :=
  ⟨fun t=>P.W (σ t),P.W0,fun i j=>limit_along_strict_steps _ _ (P.WL i j) σ ss,
    P.o,P.H,P.Q,P.S,P.G,physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G σ ss P.frame,
    (fun D h=>limit_along_strict_steps _ _ (P.iw D h) σ ss),
    (fun D h j=>limit_along_strict_steps _ _ (P.iv D h j) σ ss),(fun i=>(P.cov i).rebase σ ss)⟩

def ActivatedSimplexGuards.alongSevenResidual {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E) (σ : Nat→Nat) (ss : StrictSteps σ) :
    ActivatedSimplexGuards W Z o good s K H Q S G fr A E :=
  { σ := fun t=>L.σ (σ t)
    ss := strict_steps_compose_sequences L.σ σ L.ss ss
    θ := fun t=>L.θ (σ t)
    tp := fun t i=>L.tp (σ t) i
    tm := fun t=>L.tm (σ t)
    rate := fun i j=>limit_along_strict_steps _ _ (L.rate i j) σ ss
    probe := fun t i=>L.probe (σ t) i
    g := fun t=>L.g (σ t)
    gp := fun t=>L.gp (σ t)
    small := fun j=>limit_along_strict_steps _ _ (L.small j) σ ss
    sr := fun j=>limit_along_strict_steps _ _ (L.sr j) σ ss
    hist := fun i j ne=>(L.hist i j ne).elim
      (fun h=>Or.inl (nested_pair_coarse_along_steps _ _ _ _ _ σ ss h))
      (fun h=>Or.inr (nested_directed_sharp_along_steps _ _ _ _ σ ss h))
    Cal := fun t=>L.Cal (σ t)
    cL := fun i j=>limit_along_strict_steps _ _ (L.cL i j) σ ss
    cRoom := fun i j=>by
      obtain ⟨C,C0,N,H⟩ := L.cRoom i j
      exact ⟨C,C0,N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩ }

def ActivatedSimplexGuards.unbaseSevenResidual {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (L : ActivatedSimplexGuards (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr) A E) :
    ActivatedSimplexGuards W Z o good s K H Q S G fr A E :=
  { σ := fun t=>σ (L.σ t)
    ss := strict_steps_compose_sequences σ L.σ ss L.ss
    θ := L.θ
    tp := L.tp
    tm := L.tm
    rate := L.rate
    probe := L.probe
    g := L.g
    gp := L.gp
    small := L.small
    sr := L.sr
    hist := L.hist
    Cal := L.Cal
    cL := L.cL
    cRoom := L.cRoom }

set_option maxHeartbeats 14500000 in
theorem LowOneGuardInitialActivationSevenResidual.align_second_disjoint_guard {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (ij : i≠j) (dl : d≠l)
    (c : R) (cp : 0<c) (jz : (P.cov j).pk.weight=0)
    (relB : ∀ u,(P.cov j).pk.val u+c*v (B.D l) u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let P' := P.rebase H.stage.σ H.stage.ss
    ∃ J : LowOneGuardInitialActivationSevenResidual B j i l P' y,
      ∃ (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites i d) (B.activatesOneProbes i d)),
      ∃ (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites j l) (B.activatesOneProbes j l)),
      L.σ=R'.σ ∧ (∀ t u,R'.θ t u=J.stage.θ t u) ∧
      (∀ a b,B.activatesOneSites i d a≠B.activatesOneSites j l b) ∧
      ∀ a b,dot (B.activatesOneProbes i d a) (B.activatesOneProbes j l b)=0 := by
  intro P'
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' u : (P'.cov j).pk.val u+c*v (B.D l) u=0 := relB u
  obtain ⟨J⟩ := B.low_one_guard_initial_activation j i (Ne.symm ij) l P' jl c cp relB' K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss)
  refine ⟨J,H.stage.alongSevenResidual J.stage.σ J.stage.ss,
    J.stage.unbaseSevenResidual H.stage.σ H.stage.ss,rfl,(fun _ _=>rfl),?_,?_⟩
  · intro a b
    refine Fin.addCases (motive:=fun a=>B.activatesOneSites i d a≠B.activatesOneSites j l b) ?_ ?_ a
    · intro a
      exact Fin.addCases (motive:=fun b=>B.activatesOneSites i d (Fin.castAdd 1 a)≠B.activatesOneSites j l b)
        (fun b=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.dis i j ij a b)
        (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left,Fin.addCases_right] using Ne.symm (B.da l i a)) b
    · intro a
      exact Fin.addCases (motive:=fun b=>B.activatesOneSites i d (Fin.natAdd (B.k i+1) a)≠B.activatesOneSites j l b)
        (fun b=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left,Fin.addCases_right] using B.da d j b)
        (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using (fun h=>dl (B.di h) : B.D d≠B.D l)) b
  · have near : dot (v (B.D d)) ((P.cov j).pk.val)=0 := by
      simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H.pJ (Fin.natAdd (B.k i) (0:Fin 1))
    have vEq : (P.cov j).pk.val=(fun u=>(-c)*v (B.D l) u) := by funext u;have E:=relB u;grind only
    rw [vEq,dot_scale_right_real] at near
    have orth : dot (v (B.D d)) (v (B.D l))=0 := by
      have h:=AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
      have z:=congrArg (fun x:R=>x*(1/c)) near
      grind only
    intro a b
    refine Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i d a) (B.activatesOneProbes j l b)=0) ?_ ?_ a
    · intro a
      exact Fin.addCases (motive:=fun b=>dot (B.activatesOneProbes i d (Fin.castAdd 1 a)) (B.activatesOneProbes j l b)=0)
        (fun b=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ao i j ij a.succ b.succ)
        (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right] using B.ed i a.succ l) b
    · intro a
      exact Fin.addCases (motive:=fun b=>dot (B.activatesOneProbes i d (Fin.natAdd (B.k i) a)) (B.activatesOneProbes j l b)=0)
        (fun b=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right,
          AwgnFieldProjection.dot_comm] using B.ed j b.succ d)
        (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using orth) b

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
