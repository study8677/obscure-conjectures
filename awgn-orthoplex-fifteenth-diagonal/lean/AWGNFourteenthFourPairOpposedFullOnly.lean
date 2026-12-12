import AWGNFourteenthFourPairOpposedHeadActive
import AWGNFourteenthFourPairMixedOpposedTerminal
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

def RankFourOpposedFamilyPacketSeven.FullActiveCircuit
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
        a=2 ∧ 1≤a ∧ a≤2 ∧ Function.Injective J ∧ (∀ i,g (J i)=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) ∧
        (a=2→∀ j,(∀ i,J i≠j)→0<g j ∧ V j=(fun _=>0) ∧ ∀ k,RealConverges (fun t=>Proj t j k) 0) ∧
        ∃ i,J i=0)

set_option maxHeartbeats 25000000 in
theorem RankFourOpposedFamilyPacketSeven.second_plane_full_active_or_closed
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
    R₀.FullActiveCircuit := by
  classical
  rcases R₀.second_plane_head_active_or_closed ij ii ni nj rank iz jz r rp old K0 sp yl with done|two|one|active
  · exact Or.inl done
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl one))
  rcases active with ⟨rel,a,J,c,lo,hi,Ji,z,cp,cz,bas,ort,full,active⟩
  by_cases three : a=2
  · exact Or.inr (Or.inr (Or.inr ⟨rel,a,J,c,three,lo,hi,Ji,z,cp,cz,bas,ort,full,active⟩))
  have ae : a=1 := by omega
  subst a
  obtain ⟨u,eu⟩ := active
  let rev (u : Fin 2) : Fin 2 := if u=0 then 1 else 0
  let p := rev u
  have ne : u≠p := by
    intro e
    by_cases h : u=0
    · exfalso
      have en : (0:Fin 2)=1 := by simpa only [p,rev,h,ite_true] using e
      exact (by decide : (0:Fin 2)≠1) en
    · simp only [p,rev,h,ite_false] at e
  have choices : ∀ k : Fin 2,k=0 ∨ k=1 := by decide
  have cover (w : Fin 2) : w=u ∨ w=p := by
    rcases choices u with hu|hu <;> rcases choices w with rfl|rfl
    · exact Or.inl hu.symm
    · exact Or.inr (by simp only [p,rev,hu,ite_true])
    · exact Or.inr (by simp only [p,rev,hu,show (1:Fin 2)≠0 by decide,ite_false])
    · exact Or.inl hu.symm
  let pc := fun u=>(P.cov (I u)).pk
  let g : Fin ((2+f)+1)→R := Fin.cases R₀.Ω (Fin.addCases (fun u=>(pc u).weight) (fun _ : Fin f=>1))
  let V : Fin ((2+f)+1)→Fin (n+7)→R := Fin.cases R₀.x (Fin.addCases (fun u=>(pc u).val) y)
  let idx (j : Fin 2) := (Fin.castAdd f j).succ
  let ff (j : Fin f) := (Fin.natAdd 2 j).succ
  have ep : J p≠0 := fun e=>ne (Ji (eu.trans e.symm))
  obtain ⟨k,eqk⟩ : ∃ k : Fin 2,J p=idx k := by
    have ze : g (J p)=0 := z p
    refine Fin.cases (motive:=fun j=>g j=0→j≠0→∃ k,j=idx k) (fun _ h=>(h rfl).elim) ?_ (J p) ze ep
    intro j
    refine Fin.addCases (motive:=fun j=>g j.succ=0→j.succ≠0→∃ k,j.succ=idx k)
      (fun j _ _=>⟨j,rfl⟩) ?_ j
    intro j h
    simp only [g,Fin.cases_succ,Fin.addCases_right] at h
    grind only
  have wz : R₀.Ω=0 := by
    have h : g (J u)=0 := z u
    rw [eu] at h
    exact h
  have kz : (pc k).weight=0 := by
    have h : g (J p)=0 := z p
    rw [eqk] at h
    simpa only [g,idx,Fin.cases_succ,Fin.addCases_left] using h
  let k' := rev k
  have kk' : k≠k' := by
    intro e
    rcases choices k with h|h
    · exact (by decide : (0:Fin 2)≠1) (by simpa only [k',rev,h,ite_true] using e)
    · simp only [k',rev,h,show (1:Fin 2)≠0 by decide,ite_false] at e
  have sepIdx : Function.Injective idx := by
    intro i j h
    apply Fin.ext
    have e := congrArg (fun x : Fin ((2+f)+1)=>x.val) h
    change i.val+1=j.val+1 at e
    omega
  have out : ∀ w,J w≠idx k' := by
    intro w he
    rcases cover w with rfl|rfl
    · rw [eu] at he
      exact Fin.succ_ne_zero _ he.symm
    · rw [eqk] at he
      exact kk' (sepIdx he)
  have qkOr : dot (pc k).val (pc k').val=0 := by
    have h := ort (idx k') out p
    rw [eqk] at h
    simpa only [V,idx,Fin.cases_succ,Fin.addCases_left] using h
  have qY b : dot (pc k).val (y b)=0 := by
    have af t : J t≠ff b := by
      intro t0
      have h : g (J t)=0 := z t
      rw [t0] at h
      simp only [g,ff,Fin.cases_succ,Fin.addCases_right] at h
      grind only
    have h := ort (ff b) af p
    rw [eqk] at h
    simpa only [V,idx,ff,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using h
  have bal b : c u*R₀.x b+c p*(pc k).val b=0 := by
    have h := congrFun cz b
    change coordinates (fun t=>V (J t)) c b=0 at h
    rw [awgn_coordinates_two] at h
    have hU : V (J u)=R₀.x := by rw [eu];rfl
    have hP : V (J p)=(pc k).val := by rw [eqk];simp only [V,idx,Fin.cases_succ,Fin.addCases_left]
    rcases choices u with hu|hu
    · have hp : p=1 := by simp only [p,rev,hu,ite_true]
      have h' := h
      rw [←hu,←hp,hU,hP] at h'
      exact h' 
    · have hp : p=0 := by simp only [p,rev,hu,show (1:Fin 2)≠0 by decide,ite_false]
      rw [←hp,←hu,hP,hU] at h
      grind only
  let s₀ := c p/c u
  have sP : 0<s₀ := (dual_positive_quantities_nonzero _ _ (cp p) (cp u)).2.2.2
  have opp : R₀.x=(fun b=> -(s₀*(pc k).val b)) := by
    funext b
    apply awgn_add_eq_zero_negative
    have h := awgn_normalize_quad (c u) (c p) 0 0 (R₀.x b) ((pc k).val b) 0 0 (cp u)
      (by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using bal b)
    simpa only [s₀,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using h
  have rank' : (B.k i+B.k j)+(B.k (I k)+B.k (I k'))=4 := by
    rcases choices k with h|h
    · have e : k'=1 := by simp only [k',rev,h,ite_true]
      simpa only [h,e] using rank
    · have e : k'=0 := by simp only [k',rev,h,show (1:Fin 2)≠0 by decide,ite_false]
      rw [h,e]
      omega
  rcases R₀.mixed_opposed_terminal_seven ii ni nj k k' kk' rank' K0 sp yl wz kz s₀ sP opp qY qkOr with two|one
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
