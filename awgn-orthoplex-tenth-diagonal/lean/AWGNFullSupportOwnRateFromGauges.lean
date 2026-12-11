import AWGNPairRegularFullSupportRates
import AWGNPairRegularFullSupportFreeRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 5000000 in
theorem full_support_weighted_rates_from_nested_gauges {a d : Nat} {ι : Type}
    (X : Nat→Fin a→Fin d→R) (u : Nat→Fin a→R) (s N : Nat→R)
    (g : Fin a→ι) (K : R) (K0 : 0≤K)
    (sp : ∀ t,0<s t) (up : ∀ t i,0<u t i) (Np : ∀ t,0<N t)
    (cap : ∀ t i j,i≠j→dot (X t i) (X t j)≤K)
    (co : ∀ i j,g i=g j→NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>centroidRawProfile (X t i)) (fun t=>centroidRawProfile (X t j)))
    (sh : ∀ i j,g i≠g j→NestedDirectedSharpGauges s
      (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j))) :
    let γ := fun t i=>u t i/N t
    ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (X t) K i j*γ t j/γ t i) 0 := by
  intro γ i j
  by_cases ij : i=j
  · subst j
    have H : (fun t=>s t*s t*zeroSelfDeficit (X t) K i i*γ t i/γ t i)=(fun _=>(0:R)) := by
      funext t
      simp only [zeroSelfDeficit,ite_true,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul]
      grind only
    rw [H]
    exact limit_const (0:R)
  have D0 t : 0≤K-dot (X t i) (X t j) := by have X:=cap t i j ij;grind only
  let E := fun t=>s t*s t*(K-dot (X t i) (X t j))
  have e0 t : 0≤E t := AwgnFieldToolkit.mul_nonneg
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt (sp t)) (AwgnFieldToolkit.le_of_lt (sp t))) (D0 t)
  have absE t : realAbs (E t)=E t := by simp only [realAbs,ite_eq_left (e0 t)]
  have lim : RealConverges (fun t=>realAbs (E t)*(u t j/s t)/(u t i/s t)) 0 := by
    by_cases same : g i=g j
    · obtain ⟨la,ai,aj,L,P,lp,aip,ajp,L0,lo,hi,nL,nP,room⟩ := (co i j same).gauges
      apply scaled_same_owner_entries_vanish s la ai aj _ _ _ _ L P E (K+1)
        sp lp aip ajp (fun t=>up t i) (fun t=>up t j)
        (fun _=>centroid_raw_profile_nonneg _) (fun _=>centroid_raw_profile_nonneg _)
        (by grind only) L0 lo hi nL nP _ room
      intro t
      rw [absE]
      have C := site_profile_dot (X t) i j
      have B := (realAbs_bounds (dot (X t i) (X t j))).2.1
      have I := site_profile_ge_one (X t) i
      have J := site_profile_ge_one (X t) j
      change 1≤centroidRawProfile (X t i) at I
      change 1≤centroidRawProfile (X t j) at J
      change realAbs (dot (X t i) (X t j))≤centroidRawProfile (X t i)*centroidRawProfile (X t j) at C
      let x := centroidRawProfile (X t i)
      let y := centroidRawProfile (X t j)
      have xy : 1≤x*y := by
        have E := AwgnFieldToolkit.mul_le_mul_of_nonneg_right I (centroid_raw_profile_nonneg (X t j))
        change (1:R)*y≤x*y at E
        change 1≤y at J
        grind only
      have W := AwgnFieldToolkit.mul_le_mul_of_nonneg_left xy K0
      have K' : K-dot (X t i) (X t j)≤(K+1)*x*y := by
        change K*1≤K*(x*y) at W
        change realAbs (dot (X t i) (X t j))≤x*y at C
        grind only
      have HH := AwgnFieldToolkit.mul_le_mul_of_nonneg_left K'
        (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt (sp t)) (AwgnFieldToolkit.le_of_lt (sp t)))
      dsimp [E,x,y] at *
      exact AwgnFieldToolkit.le_trans HH (by grind only)
    · obtain ⟨g,h,η,lo,hi,C,gp,hp,ηp,lop,hi0,C0,lo1,hi1,bd,room⟩ := (sh i j same).gauges
      apply nested_owned_sharp_pair_limit s g h η (fun t=>u t i) (fun t=>u t j) (fun t=>u t i) (fun t=>u t j)
        (fun _=>1) E (fun t=>K-dot (X t i) (X t j)) 1 C lo hi 1 1
        sp gp hp ηp (fun t=>up t i) (fun t=>up t j) (fun t=>up t i) (fun t=>up t j)
        (fun _=>by grind only) (by grind only) C0 lop hi0 (by grind only) (by grind only) lo1 hi1
        (fun _=>by grind only) (fun _=>by grind only) ?_ bd room
      intro t
      rw [absE,Lean.Grind.Semiring.one_mul]
      exact AwgnFieldToolkit.le_refl
  have eq t : realAbs (E t)*(u t j/s t)/(u t i/s t)=s t*s t*zeroSelfDeficit (X t) K i j*γ t j/γ t i := by
    rw [absE,zeroSelfDeficit,ite_eq_right ij]
    have uN : u t i≠0 := by have H:=up t i;grind only
    have sN : s t≠0 := by have H:=sp t;grind only
    have nN : N t≠0 := by have H:=Np t;grind only
    have C t' (H : 0<t') (hN : t'≠0) :
        E t*(u t j/t')/(u t i/t')=E t*u t j/u t i := by
      have A := AwgnFieldToolkit.div_mul_cancel (a:=u t j) hN
      have B := AwgnFieldToolkit.div_mul_cancel (a:=u t i) hN
      have G := (dual_positive_quantities_nonzero _ _ (up t i) H).2.2.2
      have C := AwgnFieldToolkit.div_mul_cancel (a:=E t*(u t j/t'))
        (show u t i/t'≠0 by grind only)
      have D := AwgnFieldToolkit.div_mul_cancel (a:=E t*u t j) uN
      have E' : (E t*(u t j/t')/(u t i/t'))*u t i=(E t*u t j/u t i)*u t i := by grind only
      have J := congrArg (fun y:R=>y*(1/u t i)) E'
      have K := AwgnFieldToolkit.div_mul_cancel (a:=1) uN
      grind only
    exact (C (s t) (sp t) sN).trans (C (N t) (Np t) nN).symm
  simpa only [eq] using lim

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
