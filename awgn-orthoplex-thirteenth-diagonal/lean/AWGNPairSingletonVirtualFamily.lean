import AWGNVirtualOwnerScaledDeficits
import AWGNEighthExteriorVirtualOwnerFamily

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg div_mul_cancel)

def pairSingletonJoin {b : Nat} {X : Type} (A : Fin 2→X) (B : Fin b→X) : Fin (b+2)→X :=
  Fin.cases (A 0) (Fin.cases (A 1) B)

def pairSingletonGroup (b : Nat) : Fin (b+2)→Fin (b+1) :=
  Fin.cases 0 (Fin.cases 0 Fin.succ)

private theorem pair_singleton_cases {b : Nat} (P : Fin (b+2)→Prop)
    (h0 : P 0) (h1 : P (0 : Fin (b+1)).succ) (h2 : ∀ j : Fin b,P j.succ.succ) :
    ∀ i,P i := fun i=>Fin.cases h0 (fun k=>Fin.cases h1 h2 k) i

set_option maxHeartbeats 2550000 in
theorem pair_singleton_virtual_family {b d : Nat}
    (A : Nat→Fin 2→Fin d→R) (X : Nat→Fin b→Fin d→R)
    (α Θ : Nat→Fin 2→R) (s w lam M η : Nat→R)
    (μ c : Nat→Fin b→R) (rel : Fin b→R) (K : R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (wp : ∀ t,0<w t) (lamp : ∀ t,0<lam t) (ηp : ∀ t,0<η t)
    (c0 : ∀ t i,0<c t i) (rel0 : ∀ i,0<rel i)
    (cl : ∀ i,RealConverges (fun t=>c t i) (rel i))
    (ηL : RealConverges (fun t=>1/η t) 0) (ηs : RealConverges (fun t=>s t*η t) 0)
    (lamEq : ∀ t,lam t=η t*w t)
    (α0 : ∀ t i,0<α t i) (αm : ∀ t,finSum (α t)=1)
    (Θ0 : ∀ t i,0<Θ t i) (Θ1 : ∀ t i,Θ t i≤1)
    (Θbox : ∀ t i,lam t*α t i≤2*Θ t i ∧ Θ t i≤2*(lam t*α t i))
    (M0 : ∀ t,0≤M t) (Maj : ∀ t i,centroidRawProfile (A t i)≤M t*α t i)
    (Shrink : RealConverges (fun t=>s t*s t*M t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (ra : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (ash : ∀ i,RealConverges (fun t=>s t*centroidRawProfile (A t i)) 0)
    (bsh : ∀ i,RealConverges (fun t=>s t*centroidRawProfile (X t i)) 0) :
    let Z := fun t=>pairSingletonJoin (A t) (X t)
    let P := fun t i=>centroidRawProfile (Z t i)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>X t i) 0
    let β := fun t : Nat=>pairSingletonJoin (α t) (fun _ : Fin b=>1)
    let θ := fun t=>pairSingletonJoin (Θ t) (μ t)
    let wz : Nat→Fin (b+1)→R := fun t=>Fin.cases (w t) (z t)
    let lm : Nat→Fin (b+1)→R := fun t=>Fin.cases (lam t) (μ t)
    let N : Nat→Fin (b+1)→R := fun t=>Fin.cases (M t) (fun i=>centroidRawProfile (X t i))
    let B : Nat→Fin (b+1)→R := fun t=>Fin.cases (finSum (fun i=>α t i*centroidRawProfile (A t i)))
      (fun i=>centroidRawProfile (X t i))
    let U : Nat→Fin (b+1)→Fin d→R := fun t=>Fin.cases (coordinates (A t) (α t)) (X t)
    let G := fun t i j=>K-dot (U t i) (U t j)
    (∀ t i,μ t i=η t*z t i*c t i) →
    (∀ t i j,i≠j→0≤G t i j) →
    (∀ i j,i≠j→∃ x,RealConverges (fun t=>wz t i*wz t j*G t i j) x) →
    VirtualOwnerScaleFamily (pairSingletonGroup b) s β θ P wz lm N B G := by
  intro Z P z β θ wz lm N B U G μEq G0 GL
  have z0 t i : 0<z t i := compact_weight_positive _ _
  have zz t i : z t i*centroidRawProfile (X t i)=1 := compact_weight_profile_mass _ _
  have p0 (x : Fin d→R) : 0≤centroidRawProfile x := centroid_raw_profile_nonneg _
  have np (x : Fin d→R) : 1≤centroidRawProfile x := site_profile_ge_one (fun _ : Fin 1=>x) 0
  have μp t i : 0<μ t i := by rw [μEq];exact AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (ηp t) (z0 t i)) (c0 t i)
  let C : Nat→Fin (b+1)→R := fun t=>Fin.cases (1:R) (c t)
  let R' : Fin (b+1)→R := Fin.cases 1 rel
  have wp' t (i : Fin (b+1)) : 0<wz t i := Fin.cases (wp t) (z0 t) i
  have mp' t (i : Fin (b+1)) : 0<lm t i := Fin.cases (lamp t) (μp t) i
  have Ceq t (i : Fin (b+1)) : lm t i=η t*wz t i*C t i := by
    refine Fin.cases ?_ (μEq t) i
    change lam t=η t*w t*1
    rw [lamEq];grind only
  obtain ⟨massG,crossRatio⟩ :=
    common_virtual_owner_gauge_limits wz lm C η R' wp' ηp
      (fun t i=>Fin.cases (by change (0:R)<1;grind only) (c0 t) i)
      (fun i=>Fin.cases (by change (0:R)<1;grind only) rel0 i) Ceq ηL
      (fun i=>Fin.cases (limit_const 1) cl i)
  have μShr i : RealConverges (fun t=>s t*centroidRawProfile (X t i)*μ t i) 0 := by
    have E : (fun t=>s t*centroidRawProfile (X t i)*μ t i)=(fun t=>(s t*η t)*c t i) := by
      funext t;rw [μEq]
      have H:=zz t i;grind only
    have L := limit_mul _ _ _ _ ηs (cl i)
    rw [AwgnFieldToolkit.zero_mul] at L
    rwa [E]
  have aShr i : RealConverges (fun t=>s t*centroidRawProfile (A t i)*Θ t i) 0 := by
    apply scaled_bound_limit_zero _ _ (ash i)
      (fun t=>mul_nonneg (mul_nonneg (le_of_lt (sp t)) (p0 _)) (le_of_lt (Θ0 t i)))
    intro t
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (Θ1 t i) (mul_nonneg (le_of_lt (sp t)) (p0 (A t i)))
    grind only
  have bRate i : RealConverges (fun t=>s t/z t i) 0 := by
    have E : (fun t=>s t/z t i)=(fun t=>s t*centroidRawProfile (X t i)) := by
      funext t
      have M:=zz t i
      have J:=div_mul_cancel (a:=s t) (show z t i≠0 by have p:=z0 t i;grind only)
      grind only
    rw [E];exact bsh i
  have aRate : RealConverges (fun t=>s t/w t) 0 := by
    exact normal_owner_rate_above_convex_atom s w (fun t=>α t 0) wp (fun t=>α0 t 0)
      (fun t=>by have H:=nonnegative_finSum_term_le (α t) (fun j=>le_of_lt (α0 t j)) 0;rwa [αm] at H)
      (ra 0)
  have aSmall := normal_owner_mean_controls_majorant s M α (fun t i=>centroidRawProfile (A t i))
    (fun t=>le_of_lt (sp t)) (fun t i=>le_of_lt (α0 t i)) αm (fun t i=>np _) M0 Shrink
  have bSmall i : RealConverges (fun t=>s t*s t*centroidRawProfile (X t i)*centroidRawProfile (X t i)) 0 := by
    have H := limit_mul _ _ _ _ (bsh i) (bsh i)
    have E : (fun t=>(s t*centroidRawProfile (X t i))*(s t*centroidRawProfile (X t i)))=
        (fun t=>s t*s t*centroidRawProfile (X t i)*centroidRawProfile (X t i)) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have bSmallL i : RealConverges (fun t=>s t*s t*centroidRawProfile (X t i)) 0 := by
    have H := limit_mul _ _ _ _ sL (bsh i)
    have E : (fun t=>s t*(s t*centroidRawProfile (X t i)))=
        (fun t=>s t*s t*centroidRawProfile (X t i)) := by funext t;grind only
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have term t i : α t i*centroidRawProfile (A t i)≤finSum (fun j=>α t j*centroidRawProfile (A t j)) :=
    nonnegative_finSum_term_le _ (fun j=>mul_nonneg (le_of_lt (α0 t j)) (p0 _)) i
  refine ⟨sp,?_,?_,?_,wp',mp',fun t i=>p0 _,?_,?_,?_,?_,?_,?_,?_,?_,sL,?_,?_,massG,GL,?_⟩
  · intro t
    exact pair_singleton_cases _ (α0 t 0) (α0 t 1) (fun _=>by change (0:R)<1;grind only)
  · intro t
    exact pair_singleton_cases _ (Θ0 t 0) (Θ0 t 1) (μp t)
  · exact pair_singleton_cases _ (aShr 0) (aShr 1) μShr
  · exact fun t i=>Fin.cases (M0 t) (fun j=>p0 (X t j)) i
  · intro t
    exact pair_singleton_cases _ (Θbox t 0).1 (Θbox t 1).1 (fun i=>by change μ t i*1≤2*μ t i;have H:=μp t i;grind only)
  · intro t
    exact pair_singleton_cases _ (Θbox t 0).2 (Θbox t 1).2 (fun i=>by change μ t i≤2*(μ t i*1);have H:=μp t i;grind only)
  · intro t
    exact pair_singleton_cases _ (Maj t 0) (Maj t 1) (fun i=>by change centroidRawProfile (X t i)≤centroidRawProfile (X t i)*1;grind only)
  · intro t
    exact pair_singleton_cases _ (term t 0) (term t 1) (fun i=>by change (1:R)*centroidRawProfile (X t i)≤centroidRawProfile (X t i);grind only)
  · exact fun t i j ne=>G0 t _ _ ne
  · exact fun i=>Fin.cases Shrink bSmall i
  · exact fun i=>Fin.cases aSmall bSmallL i
  · exact pair_singleton_cases _ (ra 0) (ra 1) (fun i=>by
      have E : (fun t=>s t/(wz t (pairSingletonGroup b i.succ.succ)*β t i.succ.succ))=
          (fun t=>s t/z t i) := by funext t;change s t/(z t i*1)=_;grind only
      rw [E];exact bRate i)
  · exact fun i=>Fin.cases aRate bRate i
  · exact fun i j _=>⟨_,crossRatio i j⟩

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
