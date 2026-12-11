import AWGNPhysicalTwoPairNormalizedRoutes
import AWGNPhysicalDualConvexBalance
import AWGNCommonLineCoordinates
import AWGNSecondPhysicalNormalLimits
import AWGNBoundedMacroTwoPolars

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_nonneg le_of_lt)
open AwgnBisection (StrictSteps)


set_option maxHeartbeats 3200000 in
theorem physical_two_opposite_pairs_balanced_routes {m n k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (oppA : dot (v (A 1)) (v (A 0))<0)
    (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i)) (Bd : ∀ i j,B i≠A j)
    (bz : ∀ i,ω (B i)=0) (oppB : dot (v (B 1)) (v (B 0))<0)
    (cA cB : R) (cAp : 0<cA) (cBp : 0<cB)
    (relA : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (relB : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (AB : dot (v (A 0)) (v (B 0))=0)
    (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+3)→R)
    (fg : ∀ i,good (F i)) (fp : ∀ i,0<ω (F i))
    (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j) (Fi : ∀ i j,F i=F j→i=j)
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (own : ∀ t i D,good D→o i=D→dot (W t i) (Z t D)=0)
    (same : ∀ t i j,o i=o j→axisDefect (W t) i j=0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      ∃ α β : Nat→Fin 2→R,(∀ t i,0≤α t i) ∧ (∀ t i,0≤β t i) ∧
        (∀ t,finSum (α t)=1) ∧ (∀ t,finSum (β t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
      let M : Nat→Fin (k+2)→Fin (n+3)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>Z (τ t) (F i)))
      ((∃ z:R,0<z ∧ ∃ h : Fin (k+2)→R,
        (∀ i j,i≠j→∀ t,dot (M t i) (M t j)≤K) ∧
        ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (z*h i*h j)) ∨
       (∃ h : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤h i j) ∧
        let P : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases (U t) (fun i=>Z (τ t) (F i))
        ∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) (h i j)) ∨
       (∃ h : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤h i j) ∧
        let P : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases (V t) (fun i=>Z (τ t) (F i))
        ∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) (h i j)) ∨
       ((∀ i, f i=(fun _=>0)) ∧
        ∃ w u : Nat→R, (∀ t,0<w t) ∧ (∀ t,0<u t) ∧ RealConverges w 0 ∧ RealConverges u 0 ∧
        ∃ x : Fin (n+3)→R, ∃ a b : R, 0<dot x x ∧ a*b<0 ∧
          (∀ i,dot (W0 i) x=0) ∧ dot (v (A 0)) x=0 ∧ dot (v (B 0)) x=0 ∧
        normalizedPhysicalPairPacket (fun t=>W (τ t)) (fun t=>hW (τ t))
           (fun t i=>Z (τ t) (A i)) (fun t=>s (τ t)) α w (v (A 0)) (fun j=>a*x j) ∧
        normalizedPhysicalPairPacket (fun t=>W (τ t)) (fun t=>hW (τ t))
           (fun t i=>Z (τ t) (B i)) (fun t=>s (τ t)) β u (v (B 0)) (fun j=>b*x j) ∧
        (∀ t,dot (U t) (V t)≤K) ∧
        RealConverges (fun t=>w t*u t*(K-dot (U t) (V t))) (-(dot x x*a*b)) ∧
        (∃ L : Nat→R, (∀ t,0≤L t) ∧ (∀ t i,N (τ t) (A i)≤L t*α t i) ∧
         RealConverges (fun t=>s (τ t)*s (τ t)*L t*finSum (fun i=>α t i*N (τ t) (A i))) 0) ∧
        (∃ L : Nat→R, (∀ t,0≤L t) ∧ (∀ t i,N (τ t) (B i)≤L t*β t i) ∧
         RealConverges (fun t=>s (τ t)*s (τ t)*L t*finSum (fun i=>β t i*N (τ t) (B i))) 0) ∧
        ∃ J : Nat, ∃ Θ Γ : Nat→Fin 2→R, ∃ lam mu : Nat→R,
          (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
          RealConverges (fun t=>w (t+J)*(mu t/lam t)/u (t+J)) (-(a/b)) ∧
          (∀ t,finSum (Θ t)=lam t ∧ finSum (Γ t)=mu t) ∧
          (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
          (∀ t i,0<Γ t i ∧ mu t*β (t+J) i≤2*Γ t i ∧ Γ t i≤2*(mu t*β (t+J) i)) ∧
          ∀ t,orthogonalResidual (W (τ (t+J))) (hW (τ (t+J)))
            (fun j=>coordinates (fun i=>Z (τ (t+J)) (A i)) (Θ t) j+
                coordinates (fun i=>Z (τ (t+J)) (B i)) (Γ t) j)=(fun _=>0))) := by
  intro N shr gc xc sm gs xs cap
  obtain ⟨τ,τs,α,β,α0,β0,α1,β1,branches⟩ := physical_two_opposite_pairs_normalized_routes
    W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0 w ω v w0 wl vl mass az oppA
    B bg Bd bz oppB cA cB cAp cBp relA relB AB F f fg fp Fd FB Fi fl own same shr gc xc sm gs xs cap
  refine ⟨τ,τs,α,β,α0,β0,α1,β1,?_⟩
  rcases branches with h|h|h|⟨fz,wa,wb,wap,wbp,wal,wbl,x,a,b,xp,ab,xn,ex,fx,PA,PB,UV,D,LA,LB⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · right;right;right
    refine ⟨fz,wa,wb,wap,wbp,wal,wbl,x,a,b,xp,ab,xn,ex,fx,PA,PB,UV,D,LA,LB,?_⟩
    have normal (D : CentroidBlock m) (dg : good D) : ∀ i,dot (W0 i) (v D)=0 := by
      have mm : RealConverges (fun t=>w t D*N t D) 1 := by
        let Z1 := fun t (_ : Fin 1)=>Z t D
        have E := weighted_site_profile_limit Z1 (fun t=>w t D) (ω D) (v D) 0 (fun t=>w0 t D) (wl D dg) (vl D dg)
        rwa [mass D dg] at E
      have reorder (q s a b : R) : (q*s)*a*b=q*(s*b)*a := by grind only
      exact normalized_physical_owner_orthogonality W W0 WL (fun t i=>N t (o i)) s Q (fun i=>shr _ (og i))
        (fun t=>Z t D) (fun t=>w t D) (fun t=>N t D) (v D) 1
        (fun t=>w0 t D) mm (vl D dg)
        (fun t i=>by rw [←reorder Q (s t) (N t D) (N t (o i))];exact xc t D dg i)
    have ppos (D : CentroidBlock m) (dg : good D) (E : ω D=0) : 0<dot (v D) (v D) := by
      apply centroid_heavy_self_positive
      have H := mass D dg
      rwa [E,AwgnFieldToolkit.zero_add] at H
    obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>N t (o i)) s H (fun i=>shr _ (og i))
      (fun t i j=>by have P:=gc t i j;grind only)
    exact normalized_physical_pair_packets_convex_balance (fun t=>W (τ t)) W0
      (fun t=>hW (τ t)) (fun i j=>limit_along_strict_steps _ _ (WL i j) τ τs) Wo Woo
      (fun t i=>Z (τ t) (A i)) (fun t i=>Z (τ t) (B i)) (fun t=>s (τ t))
      α β α1 β1 wa wb wap wbp (v (A 0)) (v (B 0)) x a b
      (ppos _ (ag 0) (az 0)) (ppos _ (bg 0) (bz 0)) xp ab (normal _ (ag 0)) (normal _ (bg 0)) xn
      AB ex fx PA PB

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
