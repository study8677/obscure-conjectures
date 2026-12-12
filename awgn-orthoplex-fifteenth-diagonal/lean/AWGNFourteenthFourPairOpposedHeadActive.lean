import AWGNFourteenthFourPairTwoOpposedHistories
import AWGNFourteenthRankFourOpposedFamilyRoutes
import AWGNPositiveCircuitWeightView

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

def RankFourOpposedFamilyPacketSeven.HeadActiveCircuit
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {I : Fin 2→Fin B.q}
    (R₀ : RankFourOpposedFamilyPacketSeven H I) : Prop :=
    let ρ := fun t=>R₀.σ t+H.J
    let C := fun u=>B.A (I u)
    let pc := fun u=>(P.cov (I u)).pk
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (B.opposedSites i j u)) (H.α (R₀.σ t))
    let UB := fun t u=>coordinates (fun a=>Z (ρ t) (C u a)) ((pc u).α (ρ t))
    let Raw : Nat→Fin ((2+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (UA t) (Fin.addCases (UB t) (fun u=>Z (ρ t) (B.F u)))
    let xP := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (R₀.head.p u)) (R₀.head.hp t) (UA t)
    let RP := fun t k=>orthogonalResidual (fun a=>P.W (ρ t) ((pc k).p a)) ((pc k).h (ρ t)) (UB t k)
    let Proj : Nat→Fin ((2+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (xP t) (Fin.addCases (RP t) (fun u=>Z (ρ t) (B.F u)))
    let g : Fin ((2+f)+1)→R := Fin.cases R₀.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
    let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R₀.x (Fin.addCases (fun u=>(pc u).val) y)
    ((∀ a b,a≠b→RelativeScoreTail (fun t=>dot (Raw t a) (Raw t b)) (fun t=>dot (Proj t a) (Proj t b)) K) ∧
      ∃ (a : Nat) (J : Fin (a+1)→Fin ((2+f)+1)) (c : Fin (a+1)→R),
        1≤a ∧ a≤2 ∧ Function.Injective J ∧ (∀ i,g (J i)=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
        (a=2→∀ j,(∀ i,J i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Proj t j k) 0) ∧
        ∃ i,J i=0)

set_option maxHeartbeats 25000000 in
theorem RankFourOpposedFamilyPacketSeven.second_plane_head_active_or_closed
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h}
    {i j : Fin B.q} {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {I : Fin 2→Fin B.q}
    (R₀ : RankFourOpposedFamilyPacketSeven H I) (ij : i≠j) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i) (nj : ∀ k,I k≠j)
    (rank : (B.k i+B.k j)+(B.k (I 0)+B.k (I 1))=4)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a)) :
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    R₀.HeadActiveCircuit := by
  classical
  rcases R₀.second_plane_routes ij ii ni nj rank sp yl with done|⟨rel,a,J,c,lo,hi,Ji,z,cp,cz,bas,ort,full⟩
  · exact Or.inl done
  by_cases active : ∃ u,J u=0
  · exact Or.inr (Or.inr (Or.inr ⟨rel,a,J,c,lo,hi,Ji,z,cp,cz,bas,ort,full,active⟩))
  let pc := fun u=>(P.cov (I u)).pk
  let g : Fin ((2+f)+1)→R := Fin.cases R₀.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
  let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R₀.x (Fin.addCases (fun u=>(pc u).val) y)
  let idx (j : Fin 2) := (Fin.castAdd f j).succ
  let w := extendRegularWeight J c
  obtain ⟨w0,wm,ws,_,_⟩ := positive_circuit_weight_view V J Ji c cp cz bas ort
  have site u : ∃ k : Fin 2,J u=idx k := by
    have ze : g (J u)=0 := z u
    have nz : J u≠0 := fun e=>active ⟨u,e⟩
    revert ze nz
    refine Fin.cases (motive:=fun j=>g j=0→j≠0→∃ k,j=idx k) (fun _ h=>(h rfl).elim) ?_ (J u)
    intro j
    refine Fin.addCases (motive:=fun j=>g j.succ=0→j.succ≠0→∃ k,j.succ=idx k)
      (fun j _ _=>⟨j,rfl⟩) ?_ j
    intro j h
    simp only [g,Fin.cases_succ,Fin.addCases_right] at h
    grind only
  have occ (k : Fin 2) : ∃ u,J u=idx k := by
    let u : Fin (a+1) := ⟨0,by omega⟩
    let t : Fin (a+1) := ⟨1,by omega⟩
    obtain ⟨p,hp⟩ := site u
    obtain ⟨q,hq⟩ := site t
    have pq : p≠q := by
      intro e
      have ut := Ji (hp.trans ((congrArg idx e).trans hq.symm))
      exact Nat.noConfusion (congrArg (fun p : Fin (a+1)=>p.val) ut)
    have both : ∀ k : Fin 2,k=0 ∨ k=1 := by decide
    rcases both p with rfl|rfl <;> rcases both q with rfl|rfl
    · exact (pq rfl).elim
    · rcases both k with rfl|rfl
      · exact ⟨u,hp⟩
      · exact ⟨t,hq⟩
    · rcases both k with rfl|rfl
      · exact ⟨t,hq⟩
      · exact ⟨u,hp⟩
    · exact (pq rfl).elim
  have wgt k : 0<w (idx k) := (ws _).2 (occ k)
  have pz k : (pc k).weight=0 := by
    obtain ⟨u,e⟩ := occ k
    have h : g (J u)=0 := z u
    rw [e] at h
    simpa only [g,idx,Fin.cases_succ,Fin.addCases_left] using h
  have only (k : Fin ((2+f)+1)) (avoid : ∀ i : Fin 2,k≠idx i) : w k=0 :=
    extend_regular_weight_at_inactive J c k (fun u e=>by obtain ⟨i,eq⟩ := site u;exact avoid i (e.symm.trans eq))
  let x := w (idx 0)
  let p := w (idx 1)
  have cn : 0<p/x := (dual_positive_quantities_nonzero _ _ (wgt 1) (wgt 0)).2.2.2
  have cancel u : (pc 0).val u+(p/x)*(pc 1).val u=0 := by
    have h := congrFun wm u
    have h0 : w 0=0 := only 0 (fun i e=>Fin.succ_ne_zero _ e.symm)
    have hf : (fun j : Fin f=>w ((Fin.natAdd 2 j).succ))=(fun _=>0) := by
      funext j
      apply only
      intro i e
      have v := congrArg (fun k : Fin ((2+f)+1)=>k.val) e
      change 2+j.val+1=i.val+1 at v
      omega
    change finSum (fun a=>w a*V a u)=0 at h
    rw [AwgnFieldProjection.finSum_succ,h0,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at h
    have h1 : coordinates (AwgnFieldProjection.joinVectors (fun k : Fin 2=>(pc k).val) y) (fun a=>w a.succ) u=0 := h
    rw [AwgnFieldProjection.join_coordinates] at h1
    change coordinates (fun k : Fin 2=>(pc k).val) (fun a=>w (idx a)) u+
      coordinates y (fun j=>w ((Fin.natAdd 2 j).succ)) u=0 at h1
    rw [hf] at h1
    have zz : coordinates y (fun _=>0) u=0 := by
      simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
    rw [zz,AwgnFieldToolkit.add_zero,awgn_coordinates_two] at h1
    have h1 := awgn_normalize_quad x p 0 0 ((pc 0).val u) ((pc 1).val u) 0 0 (wgt 0) (by
      simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero,x,p] using h1)
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h1
  rcases B.pure_four_pairs_two_opposed_histories_terminal ij (fun e=>(by decide : (0:Fin 2)≠1) (ii e))
    (ni 0) (nj 0) (ni 1) (nj 1) rank P iz jz (pz 0) (pz 1) r (p/x) rp cn old cancel K0 sp y yl with two|one
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl one))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
