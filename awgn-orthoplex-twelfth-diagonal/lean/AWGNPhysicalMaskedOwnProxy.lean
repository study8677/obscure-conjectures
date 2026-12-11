import AWGNMaskedConvexProxyScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 2300000 in
/-- The virtual inactive rows support an independent capped raw score.
Their receiver load can vanish after an own-subframe projection. -/
theorem physical_masked_virtual_receiver_own_proxy {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (live : Fin a→Bool) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : VirtualOwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H Q G M K C B : R)
    (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (M0 : 0≤M) (K0 : 0≤K) (C0 : 0≤C) (B0 : 0≤B)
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
    (G' : Nat→Fin d→R)
    (perAtom : ∀ i,live i=true→RelativeScoreTail (fun t=>dot (Z t i) (G' t)) (fun t=>dot (Z t i) (F t)) K)
    (external : ∀ t i j,o i=some j→live j=true→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (G' t)))
    (inactive : ∀ t i j,o i=some j→live j=false→dot (W t i) (F t)=0)
    (bd : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤B)
    (absorb : ∀ t,orthogonalResidual (W t) (hw t) (F t)=orthogonalResidual (W t) (hw t) (G' t)) :
    let U := fun t=>coordinates (maskOwnerSource live (Z t)) (θ t)
    ∃ J : Nat,RelativeScoreTail (fun t=>dot (U (t+J)) (G' (t+J)))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J)))
        (orthogonalResidual (W (t+J)) (hw (t+J)) (G' (t+J)))) K := by
  intro U
  let raw := fun t i=>dot (Z t i) (G' t)
  let Rw := fun t=>finSum (fun i=>if live i then θ t i*raw t i else 0)
  have eq t : dot (U t) (G' t)=Rw t := by
    rw [AwgnFieldProjection.dot_comm];unfold U;rw [AwgnFieldProjection.dot_coordinates]
    dsimp only [Rw,raw]
    congr 1
    funext i
    cases J:live i
    · simp only [maskOwnerSource,J,Bool.false_eq_true,ite_false,AwgnFieldProjection.dot_zero_right,AwgnFieldToolkit.mul_zero]
    · simp only [maskOwnerSource,J,ite_true,AwgnFieldProjection.dot_comm (G' t)]
  have H := masked_convex_proxy_score_tail Z F G' θ live K K0 (fun t i=>le_of_lt (S.tp t i)) mass perAtom
  obtain ⟨_,e1,e2,e10,e20,e1L,e2L,proxy⟩ := H
  have err t : realAbs (Rw t-dot (U t) (F t))≤e1 t*(K-Rw t)+e2 t := by
    have H := proxy t
    change realAbs (dot (U t) (G' t)-dot (U t) (F t))≤e1 t*(K-dot (U t) (G' t))+e2 t at H
    rwa [eq] at H
  obtain ⟨J,JH⟩ := physical_masked_virtual_proxy_receiver W hw Z F o g live s α θ N w lam L P D S Nw
    H Q G M K C B H0 Q0 G0 M0 K0 C0 B0 Nw0 owned free coarse sharp force forceSharp mass raw
    (fun t i hi=>(perAtom i hi).1 t) external inactive bd e1 e2 e10 e20 e1L e2L err
  refine ⟨J,?_⟩
  have E1 : (fun t=>dot (U (t+J)) (G' (t+J)))=(fun t=>Rw (t+J)) := funext (fun t=>eq (t+J))
  rw [E1]
  simpa only [absorb] using JH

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
