import AWGNFourteenthOneGuardCoverGuardUntilTriangle
import AWGNAlignedTwoHistoryCoverTriangleSeven
import AWGNAlignedHistoricalOpposedRetainedCoverSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_cover_guard_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (z : Fin B.q) (L : LowOneGuardInitialActivationSevenResidual B i z d P y)
    (jdis : ∀ u a,B.A j u≠B.activatesOneSites i d a)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (initial : (P.cov i).pk.val=(fun a=> -(r*v (B.D d) a)))
    (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (second : (P.cov j).pk.val=(fun a=> -(u*v (B.D l) a)))
    (rank : (B.k i+1+(B.k j+1))+B.k k=5)
    (kd : ∀ u a,B.A k u≠B.activatesOneSites i d a) :
    let E := B.activatesOneProbes i d
    let _D := B.activatesOneProbes j l
    let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
    let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
    let Q := joinVectors E (joinVectors T U)
    (∀ a,dot (Q a) (v (B.D l))=0) →
    (∀ a,dot (E a) (P.cov k).pk.val=0) →
    (Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
      Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1)) := by
  intro E D T U Q qg ek
  rcases B.one_guard_cover_guard_until_triangle i j k ij ik jk d l dl P K0 sp y yl z L jdis σ ss X
    iz r rp initial jz u up second rank kd qg ek with done|rest
  · exact done
  let ρ := fun t=>L.stage.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.stage.σ σ L.stage.ss ss
  let ps := P.rebase ρ rs
  let act := L.stage.exactSample σ ss
  obtain ⟨H,δ,ds,PA,PB,_,_,am,vi,vw,_,_,_,vy,_,vb,vk,z,⟨a,ap,bal,ind⟩,fy⟩ := rest
  let Lt := act.along H.stage.σ H.stage.ss
  have time t : H.stage.σ t=Lt.σ t := rfl
  let zs := fun t=>Z (ρ t)
  let Ss := fun t=>s (ρ t)
  have spp t : 0<Ss t := sp (ρ t)
  have yL a b : RealConverges (fun t=>zs t (B.F a) b) (y a b) := limit_along_strict_steps _ _ (yl a b) ρ rs
  let C : Fin 2→Fin (n+7)→R := Fin.cases PB.val (fun _ : Fin 1=>(ps.cov k).pk.val)
  let V := joinVectors (joinVectors E D) U
  let J := joinVectors C V
  have zi : CoordinateIndependent C := ind
  have cw a b : dot (ps.W0 a) (C b)=0 :=
    Fin.cases (motive:=fun b=>dot (ps.W0 a) (C b)=0) (PB.orthW a) (fun _=>(ps.cov k).pk.Wval a) b
  have cy a b : dot (C a) (y b)=0 := fy a.succ b
  have vc a b : dot (V a) (C b)=0 :=
    Fin.cases (motive:=fun b=>dot (V a) (C b)=0) (vb a) (fun _=>vk a) b
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ zi vi
    (fun a b=>(dot_comm _ _).trans (vc b a))
  have jw a b : dot (ps.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (ps.W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using cw a b)
    (fun b=>by
      have h := vw a b
      change dot (ps.W0 a) (V b)=0 at h
      simpa only [J,joinVectors,Fin.addCases_right] using h) b
  have jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using cy a b)
    (fun a=>by
      have h := vy a b
      change dot (V a) (y b)=0 at h
      simpa only [J,joinVectors,Fin.addCases_right] using h) a
  let c : Fin 2→R := fun i=>a i.succ/a 0
  have cp i : 0<c i := (dual_positive_quantities_nonzero _ _ (ap i.succ) (ap 0)).2.2.2
  have dep : coordinates C c=(fun b=> -(PA.val b)) := by
    funext b
    have H := congrFun bal b
    rw [awgn_coordinates_three] at H
    change a 0*PA.val b+a 1*C 0 b+a 2*C 1 b=0 at H
    have hn := awgn_normalize_quad (a 0) (a 1) (a 2) 0 (PA.val b) (C 0 b) (C 1 b) 0 (ap 0)
      (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using H)
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change (a 1/a 0)*C 0 b+(a 2/a 0)*C 1 b= -(PA.val b)
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] at hn
    grind only
  let τ := fun t=>Lt.σ (δ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lt.σ δ Lt.ss ds
  let pss := ps.rebase τ ts
  have kz : (pss.cov k).pk.weight=0 := z 2
  obtain ⟨rates⟩ := (pss.cov k).centered pss.WL pss.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a b=>pss.iv _ (B.am k a) b)
  have win := aligned_two_history_cover_triangle_terminal_seven Lt H.stage time δ ds PA PB (ps.cov k).pk
    (z 0) (z 1) (z 2) L.mem H.mem (B.am k) L.inj H.inj (B.ai k) am
    (fun a b=>Ne.symm (kd b a)) (fun a b=>Ne.symm (H.jdis b a)) c cp dep B.F B.fm L.fdis H.fdis (fun a b=>B.fa a k b)
    y yL K0 spp ps.WL ps.iw ps.iv (by omega) ji jw jy rates
  exact Or.inr (Or.inr (win.unbase rs))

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
