import AWGNNestedFiveEntryCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

structure NestedFreeAtomRoom (s m u N : Nat→R) : Prop where
  bounds : ∃ v α L : Nat→R,
    (∀ t,0<v t) ∧ (∀ t,0<α t) ∧ (∀ t,0≤L t) ∧ (∀ t,v t*α t≤2*u t) ∧
    (∀ t,N t≤L t*α t) ∧ RealConverges (fun t=>s t*s t*L t) 0 ∧
    RealConverges (fun t=>s t*m t/v t) 0

set_option maxHeartbeats 4000000 in
theorem nested_five_physical_exact_zero_receiver {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin 5→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin 5)) (s m : Nat→R) (u θ N : Nat→Fin 5→R) (Nw : Nat→Fin n→R)
    (H Q G S B K C E : R) (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (S0 : 0≤S) (B0 : 0≤B)
    (K0 : 0≤K) (C0 : 0≤C) (E0 : 0≤E)
    (sp : ∀ t,0<s t) (mp : ∀ t,0<m t) (up : ∀ t i,0<u t i) (tp : ∀ t i,0<θ t i)
    (mass : ∀ t,finSum (θ t)=1)
    (lo : ∀ t i,(1/4:R)*(1/m t)*u t i≤θ t i) (hi : ∀ t i,θ t i≤4*(1/m t)*u t i)
    (n0 : ∀ t i,0≤N t i) (nw0 : ∀ t i,0≤Nw t i)
    (own : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤B)
    (gc : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (xc : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (gs : ∀ t i j u v,o i=some u→o j=some v→u≠v→
      realAbs (axisDefect (W t) i j)≤G*(s t*s t)*(K-dot (Z t u) (Z t v)))
    (xs : ∀ t i j u,o j=some u→u≠i→
      realAbs (dot (W t j) (Z t i))≤S*s t*(K-dot (Z t u) (Z t i)))
    (ss : RealConverges s 0) (shr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (coA : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (exteriorSiteA i)) (fun t=>u t (exteriorSiteA j))
      (fun t=>N t (exteriorSiteA i)) (fun t=>N t (exteriorSiteA j)))
    (coB : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (exteriorSiteB i)) (fun t=>u t (exteriorSiteB j))
      (fun t=>N t (exteriorSiteB i)) (fun t=>N t (exteriorSiteB j)))
    (sh : ∀ i j,exteriorGroups i≠exteriorGroups j→NestedDirectedSharpGauges s
      (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (Z t i) (Z t j)))
    (fr : ∀ i,NestedFreeAtomRoom s m (fun t=>u t i) (fun t=>N t i))
    (cap : ∀ t j,dot (Z t j) (F t)≤K)
    (ext : ∀ t i j,o i=some j→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (freeR : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤E)
    (zero : ∀ t j,orthogonalResidual (W t) (hW t) (coordinates (Z t) (θ t)) j=0) :
    RealConverges (fun t=>dot (coordinates (Z t) (θ t)) (F t)) 0 := by
  have fr' (i : Fin 5) (X : Nat→R) (J : R) (J0 : 0≤J)
      (Xb : ∀ t,realAbs (X t)≤J*(s t*s t)*N t i) :
      RealConverges (fun t=>realAbs (X t)/(θ t i/s t)) 0 := by
    obtain ⟨v,α,L,vp,αp,L0,comp,nL,sm,room⟩ := (fr i).bounds
    have M t : 0≤m t := le_of_lt (mp t)
    have C t : v t*α t≤2*(4*m t)*θ t i := by
      have A := mul_le_mul_of_nonneg_left (lo t i) (mul_nonneg (show (0:R)≤8 by grind only) (M t))
      have B := div_mul_cancel (a:=1) (show m t≠0 by have p:=mp t;grind only)
      have I := div_mul_cancel (a:=(1:R)) (show (4:R)≠0 by grind only)
      have Aeq : 8*m t*((1/4:R)*(1/m t)*u t i)=2*u t i := by
        calc
          _ = 2*((1/4:R)*4)*((1/m t)*m t)*u t i := by grind only
          _ = _ := by rw [I,B];grind only
      rw [Aeq] at A
      have AC : 2*u t i≤2*(4*m t)*θ t i := by
        have E : (8:R)*m t*θ t i=2*(4*m t)*θ t i := by grind only
        rwa [E] at A
      exact AwgnFieldToolkit.le_trans (comp t) AC
    have T := dual_scale_const_limit _ 4 room
    have Eq t : 4*(s t*m t/v t)=s t*(4*m t)/v t := by grind only
    exact nested_free_owned_ratio_vanish s (fun t=>4*m t) v α L (fun t=>N t i) X (fun t=>θ t i) J
      sp (fun t=>mul_pos (by grind only) (mp t)) vp αp (fun t=>tp t i) L0 J0 C nL Xb sm
      (by simpa only [Eq] using T)
  have K' := nested_five_owned_kernel s (fun t=>1/m t) Z N u θ K (1/4) 4
    sp (fun t=>inverse_positive_of_positive _ (mp t)) (by grind only) (by grind only)
    up tp n0 lo hi shr coA coB sh
  have L := nested_mixed_physical_entries W Z o s θ N Nw H Q G S B K
    H0 Q0 G0 S0 B0 sp tp mass n0 nw0 own free gc xc gs xs ss shr fr' K'
  exact nested_entry_limits_exact_residual_raw_score W hW Z F o s θ K C E K0 C0 E0
    sp tp mass cap ext freeR L.1 L.2 zero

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
