import AWGNMaskedVirtualOwnerReceiver
import AWGNProxyWeightedReceiverLoad

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 2300000 in
/-- The virtual inactive rows support an independent capped raw score.
Their receiver load can vanish after an own-subframe projection. -/
theorem physical_masked_virtual_proxy_receiver {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (live : Fin a→Bool) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : VirtualOwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H Q G M K C B : R)
    (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (M0 : 0≤M) (_K0 : 0≤K) (C0 : 0≤C) (B0 : 0≤B)
    (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j u v,o i=some u→o j=some v→g u≠g v→
      realAbs (axisDefect (W t) i j)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v))
    (force : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (forceSharp : ∀ t i j u,o j=some u→g u≠g i→
      realAbs (dot (W t j) (Z t i))*(α t u*α t i)≤C*s t*D t (g u) (g i))
    (mass : ∀ t,finSum (fun i=>if live i then θ t i else 0)=1)
    (raw : Nat→Fin a→R)
    (cap : ∀ t i,live i=true→raw t i≤K)
    (external : ∀ t i j,o i=some j→live j=true→realAbs (dot (W t i) (F t))≤C*s t*(K-raw t j))
    (inactive : ∀ t i j,o i=some j→live j=false→dot (W t i) (F t)=0)
    (bd : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤B)
    (e1 e2 : Nat→R) (e10 : ∀ t,0≤e1 t) (e20 : ∀ t,0≤e2 t)
    (e1L : RealConverges e1 0) (e2L : RealConverges e2 0)
    (proxy : ∀ t,
      let Rw := finSum (fun i=>if live i then θ t i*raw t i else 0)
      realAbs (Rw-dot (coordinates (maskOwnerSource live (Z t)) (θ t)) (F t))≤e1 t*(K-Rw)+e2 t) :
    let U := fun t=>coordinates (maskOwnerSource live (Z t)) (θ t)
    let Rw := fun t=>finSum (fun i=>if live i then θ t i*raw t i else 0)
    ∃ J : Nat,RelativeScoreTail (fun t=>Rw (t+J))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J)))
        (orthogonalResidual (W (t+J)) (hw (t+J)) (F (t+J)))) K := by
  intro U Rw
  let ρ := fun t i=>match o i with | some j=>θ t j/s t | none=>1
  let Z' := fun t=>maskOwnerSource live (Z t)
  have Z0 (x : Fin d→R) : realAbs (dot x (fun _=>0))=0 := by
    rw [AwgnFieldProjection.dot_zero_right]
    unfold realAbs;split <;> grind only
  have f0 t i j : realAbs (dot (W t j) (Z' t i))≤Q*s t*Nw t j*N t i := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0]
      exact mul_nonneg (mul_nonneg (mul_nonneg Q0 (le_of_lt (S.sp t))) (Nw0 t j)) (S.n0 t i)
    · simpa only [Z',maskOwnerSource,E,ite_true] using force t i j
  have fs t i j u (hj : o j=some u) (ne : g u≠g i) :
      realAbs (dot (W t j) (Z' t i))*(α t u*α t i)≤C*s t*D t (g u) (g i) := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0,
        AwgnFieldToolkit.zero_mul]
      exact mul_nonneg (mul_nonneg C0 (le_of_lt (S.sp t))) (S.g0 t u i ne)
    · simpa only [Z',maskOwnerSource,E,ite_true] using forceSharp t i j u hj ne
  have ρp t i : 0<ρ t i := by
    cases H:o i with
    | none => simp only [ρ,H];grind only
    | some j => simpa only [ρ,H] using (dual_positive_quantities_nonzero _ _ (S.tp t j) (S.sp t)).2.2.2
  have scale t i j (h : o i=some j) (_ : live j=true) : ρ t i*s t=θ t j := by
    simp only [ρ,h]
    exact AwgnFieldToolkit.div_mul_cancel (by have H:=S.sp t;grind only)
  have freeRecv t i (h : o i=none) : ρ t i*realAbs (dot (W t i) (F t))≤B := by
    simpa only [ρ,h,Lean.Grind.Semiring.one_mul] using bd t i h
  have load t := proxy_weighted_receiver_load o live (θ t) (raw t) (fun i=>dot (W t i) (F t)) (ρ t)
    (s t) K C B C0 B0 (fun i=>le_of_lt (S.tp t i)) (mass t) (ρp t) (cap t)
    (scale t) (external t) (inactive t) (freeRecv t)
  have N0 := nat_real_nonnegative n
  exact scaled_row_proxy_relative_score_tail W hw U F ρ K ((n:R)*C) ((n:R)*B)
    ρp (mul_nonneg N0 C0) (mul_nonneg N0 B0)
    (physical_virtual_owner_gram_vanish W o g s α θ N w lam L P D S Nw H G M H0 G0 M0 Nw0 owned free coarse sharp)
    (weighted_raw_forcing_from_entry_limits W Z' θ ρ (fun t i=>le_of_lt (S.tp t i)) ρp
      (physical_virtual_owner_forcing_vanish W Z' o g s α θ N w lam L P D S Nw Q C M Q0 C0 Nw0 owned free f0 fs))
    Rw e1 e2 (fun t=>(load t).1) e10 e20 e1L e2L proxy (fun t=>(load t).2)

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
