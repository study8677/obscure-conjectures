import AWGNPairRegularSharpFamily
import AWGNPairRegularPhysicalFrameScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 7500000 in
theorem pair_regular_full_support_sharp {b d : Nat}
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (α α' : Nat→Fin 2→R) (z β : Nat→Fin b→R) (s w : Nat→R)
    (K : R) (c aDef : Fin b→R) (v : Fin b→Fin d→R)
    (ap : ∀ t i,0<α t i) (_ap' : ∀ t i,0<α' t i) (βp : ∀ t i,0<β t i)
    (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i) (cp : ∀ i,0<c i)
    (am : ∀ t,finSum (α t)=1)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (cap : ∀ t i j,dot (A t i) (B t j)≤K)
    (AB : ∀ j,RealConverges (fun t=>w t*z t j*(K-dot (coordinates (A t) (α t)) (B t j))) (aDef j))
    (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (vL : ∀ i j,RealConverges (fun t=>z t i*B t i j) (v i j))
    (ra : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (rb : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (βL : ∀ i,RealConverges (fun t=>w t*β t i/z t i) (c i)) :
    let X := fun t=>pairRegularSites (A t) (B t)
    let u := fun t=>pairRegularSites (α' t) (β t)
    ∀ i j,pairRegularGroup i≠pairRegularGroup j→NestedDirectedSharpGauges s
      (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j)) := by
  classical
  intro X u
  let η := fun t=>1/w t
  let g := fun t=>pairRegularSites (fun i=>w t*α t i) (z t)
  have ηp t := inverse_positive_of_positive _ (wp t)
  have lowB (i : Fin b) : ∃ l h:R,0<l ∧ 0<h ∧
      (∀ t,l*η t*z t i≤β t i) ∧ (∀ t,β t i≤h*η t*z t i) := by
    have E t : β t i/(η t*z t i)=w t*β t i/z t i := by
      have wN : w t≠0 := by have P:=wp t;grind only
      have zN : z t i≠0 := by have P:=zp t i;grind only
      have Q := div_mul_cancel (a:=1) wN
      have A := div_mul_cancel (a:=w t*β t i) zN
      have P := mul_pos (ηp t) (zp t i)
      have B := div_mul_cancel (a:=β t i) (show η t*z t i≠0 by grind only)
      have Y := div_mul_cancel (a:=1) (show η t*z t i≠0 by grind only)
      have T := congrArg (fun a:R=>a*(1/(η t*z t i))) (show
        (β t i/(η t*z t i))*(η t*z t i)=(w t*β t i/z t i)*(η t*z t i) by dsimp only [η] at *;grind only)
      grind only
    simpa only [show ∀ a b c:R,a*(b*c)=a*b*c by intros;grind only] using nested_gauge_calibration_from_ratio (fun t=>β t i) (fun t=>η t*z t i) (c i)
      (fun t=>βp t i) (fun t=>mul_pos (ηp t) (zp t i)) (cp i) (by simpa only [E] using βL i)
  let l i := Classical.choose (lowB i)
  let h i := Classical.choose (Classical.choose_spec (lowB i))
  have box i := Classical.choose_spec (Classical.choose_spec (lowB i))
  have lp i : 0<l i := (box i).1
  have hp i : 0<h i := (box i).2.1
  have lB i := (box i).2.2.1
  have hB i := (box i).2.2.2
  have q j := scaled_one_sided_macro_deficit_atom_bound A (fun t=>B t j) α w (fun t=>z t j) K (aDef j)
    (fun t i=>le_of_lt (ap t i)) am (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (zp t j))
    (fun t i=>cap t i j) (AB j)
  let CB i := Classical.choose (q i)
  have CBp i := (Classical.choose_spec (q i)).1
  have CBb i := (Classical.choose_spec (q i)).2
  let L := pairRegularSites (fun _=>(1/2:R)) l
  let H := pairRegularSites (fun _=>(2:R)) h
  have aE t i : η t*(w t*α t i)=α t i := by
    have J := div_mul_cancel (a:=1) (show w t≠0 by have P:=wp t;grind only)
    dsimp only [η]
    grind only
  have gP t : ∀ i,0<g t i := Fin.addCases (motive:=fun i=>0<g t i)
    (fun i=>by change 0<g t (pairRegularA i);simpa only [g,pairRegular_A] using mul_pos (wp t) (ap t i))
    (fun i=>by change 0<g t (pairRegularB i);simpa only [g,pairRegular_B] using zp t i)
  have low t : ∀ i,L i*η t*g t i≤u t i := by
    refine Fin.addCases (motive:=fun i=>L i*η t*g t i≤u t i) ?_ ?_
    · intro i
      change L (pairRegularA i)*η t*g t (pairRegularA i)≤u t (pairRegularA i)
      simp only [L,g,u,pairRegular_A]
      have A := aE t i
      have B := lo t i
      have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B (show (0:R)≤1/2 by grind only)
      grind only
    · intro i
      change L (pairRegularB i)*η t*g t (pairRegularB i)≤u t (pairRegularB i)
      simpa only [L,g,u,pairRegular_B] using lB i t
  have high t : ∀ i,u t i≤H i*η t*g t i := by
    refine Fin.addCases (motive:=fun i=>u t i≤H i*η t*g t i) ?_ ?_
    · intro i
      change u t (pairRegularA i)≤H (pairRegularA i)*η t*g t (pairRegularA i)
      simp only [H,g,u,pairRegular_A]
      have A := aE t i
      have B := hi t i
      grind only
    · intro i
      change u t (pairRegularB i)≤H (pairRegularB i)*η t*g t (pairRegularB i)
      simpa only [H,g,u,pairRegular_B] using hB i t
  have room : ∀ i,RealConverges (fun t=>s t/g t i) 0 := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s t/g t i) 0) ?_ ?_
    · intro i
      change RealConverges (fun t=>s t/g t (pairRegularA i)) 0
      simpa only [g,pairRegular_A] using ra i
    · intro i
      change RealConverges (fun t=>s t/g t (pairRegularB i)) 0
      simpa only [g,pairRegular_B] using rb i
  intro i j ne
  have Hval : (pairRegularGroup i).val≠(pairRegularGroup j).val := fun e=>ne (Fin.ext e)
  refine pair_regular_sharp_family s X u g η (fun i=> (pairRegularGroup i).val) K L H gP ηp ?_ ?_ low high room ?_ i j Hval
  · refine Fin.addCases (motive:=fun i=>0<L i) ?_ ?_
    · intro i;change 0<L (pairRegularA i);simp only [L,pairRegular_A];grind only
    · intro i;change 0<L (pairRegularB i);simpa only [L,pairRegular_B] using lp i
  · refine Fin.addCases (motive:=fun i=>0≤H i) ?_ ?_
    · intro i;change 0≤H (pairRegularA i);simp only [H,pairRegular_A];grind only
    · intro i;change 0≤H (pairRegularB i);simpa only [H,pairRegular_B] using le_of_lt (hp i)
  · let P := fun i j=>(pairRegularGroup i).val≠(pairRegularGroup j).val→∃ C:R,0≤C ∧
        ∀ t,(g t i*g t j)*(K-dot (X t i) (X t j))≤C
    change ∀ i j,P i j
    refine Fin.addCases (motive:=fun i=>∀ j,P i j) ?_ ?_
    · intro i
      refine Fin.addCases (motive:=P (pairRegularA i)) ?_ ?_
      · intro j h
        apply False.elim
        apply h
        change (pairRegularGroup (pairRegularA i)).val=(pairRegularGroup (pairRegularA j)).val
        simp only [pairRegularGroup,pairRegular_A]
      · intro j _
        exact ⟨CB j,le_of_lt (CBp j),fun t=>by
          change (g t (pairRegularA i)*g t (pairRegularB j))*(K-dot (X t (pairRegularA i)) (X t (pairRegularB j)))≤CB j
          simpa only [g,X,pairRegular_A,pairRegular_B] using CBb j t i⟩
    · intro i
      refine Fin.addCases (motive:=P (pairRegularB i)) ?_ ?_
      · intro j _
        refine ⟨CB i,le_of_lt (CBp i),fun t=>?_⟩
        change (g t (pairRegularB i)*g t (pairRegularA j))*(K-dot (X t (pairRegularB i)) (X t (pairRegularA j)))≤CB i
        simp only [g,X,pairRegular_A,pairRegular_B]
        rw [dot_comm]
        have V := CBb i t j
        grind only
      · intro j _
        have D := scaled_deficit_of_canonical_raw_limits (fun t=>B t i) (fun t=>B t j)
          (fun t=>z t i) (fun t=>z t j) (v i) (v j) K (zL i) (zL j) (vL i) (vL j)
        obtain ⟨C,Cp,Cb⟩ := dual_global_positive_bound_of_convergence _ _ D
        refine ⟨C,le_of_lt Cp,fun t=>?_⟩
        change (g t (pairRegularB i)*g t (pairRegularB j))*(K-dot (X t (pairRegularB i)) (X t (pairRegularB j)))≤C
        simp only [g,X,pairRegular_B]
        exact AwgnFieldToolkit.le_trans (realAbs_bounds _).2.2 (Cb t)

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
