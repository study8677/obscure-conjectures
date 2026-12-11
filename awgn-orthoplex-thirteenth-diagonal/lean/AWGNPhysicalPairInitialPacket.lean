import AWGNPhysicalSimplexOwnerCompactExactPacket
import AWGNOppositePairSimplexData
import AWGNHeavyRetunedInverseDensity
import AWGNTwoOwnerExternalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel le_trans mul_le_mul_of_nonneg_left)
open AwgnBisection (StrictSteps)


noncomputable def rawCentroidInverse {m d : Nat} (Z : Nat→CentroidBlock m→Fin d→R)
    (t : Nat) (D : CentroidBlock m) : R :=
  compactSiteWeight (fun _ : Fin 1=>Z t D) 0

structure PhysicalPairInitialPacket {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (v : CentroidBlock m→Fin d→R) where
  r : Nat
  p : Fin r→Fin n
  rho : Fin r→Fin 2
  labels : ∀ i,o (p i)=A (rho i)
  covers : ∀ i,(∃ j,o i=A j)→∃ q,p q=i
  inj : ∀ i j,p i=p j→i=j
  ind : ∀ t,CoordinateIndependent (fun i=>W t (p i))
  alpha : Nat→Fin 2→R
  positive : ∀ t i,0<alpha t i
  mass : ∀ t,finSum (alpha t)=1
  budget : Nat→R
  budget0 : ∀ t,0≤budget t
  budget_dom : ∀ t i,centroidRawProfile (Z t (A i))≤budget t*alpha t i
  budget_decay : RealConverges
    (fun t=>s t*s t*budget t*finSum (fun i=>alpha t i*centroidRawProfile (Z t (A i)))) 0
  inverse_density : ∀ i,RealConverges (fun t=>rawCentroidInverse Z t (A i)/alpha t i) 0
  align : Nat→Fin d→R
  align_limit : ∀ j,RealConverges (fun t=>align t j) (v (A 0) j)
  align_orth : ∀ t,dot (align t)
    (orthogonalResidual (fun j=>W t (p j)) (ind t) (coordinates (fun j=>Z t (A j)) (alpha t)))=0
  err : Nat→R
  err0 : ∀ t,0≤err t
  err_limit : RealConverges err 0
  external : ∀ t D,good D→(∀ i,D≠A i)→
    let U := coordinates (fun i=>Z t (A i)) (alpha t)
    let P := orthogonalResidual (fun j=>W t (p j)) (ind t) U
    dot U (Z t D)≤K ∧ realAbs (dot U (Z t D)-dot P (Z t D))≤err t*(K-dot U (Z t D))
  axis : Nat→R
  axis0 : ∀ t,0≤axis t
  axis_limit : RealConverges axis S
  axis_external : ∀ t i,(∀ j,o i≠A j)→
    let U := coordinates (fun i=>Z t (A i)) (alpha t)
    let P := orthogonalResidual (fun j=>W t (p j)) (ind t) U
    realAbs (dot (W t i) P)≤s t*axis t*(K-dot U (Z t (o i)))
  coef : Nat→R
  coef0 : ∀ t,0≤coef t
  coef_limit : RealConverges (fun t=>s t*s t*coef t) 0
  coef_bound : ∀ t i,realAbs (projectionCoefficients (fun j=>W t (p j)) (ind t)
      (coordinates (fun j=>Z t (A j)) (alpha t)) i)≤s t*coef t*alpha t (rho i)
  L : R
  q : Fin d→R
  L0 : 0≤L
  L_limit : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>
    orthogonalResidual (fun j=>W t (p j)) (ind t) (coordinates (fun j=>Z t (A j)) (alpha t))) 0) L
  q_limit : ∀ j,RealConverges
    (fun t=>let P := orthogonalResidual (fun i=>W t (p i)) (ind t) (coordinates (fun i=>Z t (A i)) (alpha t))
            compactSiteWeight (fun _ : Fin 1=>P) 0*P j) (q j)
  q_mass : L+coordSize q=1
  q_normal : ∀ i,dot (W0 i) q=0
  q_own : dot (v (A 0)) q=0

set_option maxHeartbeats 2800000 in
theorem physical_opposite_pair_initial_packet {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (c : R) (cp : 0<c) (first_pos : 0<dot (v (A 0)) (v (A 0)))
    (rel : ∀ j,v (A 1) j= -(c*v (A 0) j)) (az : ∀ i,ω (A i)=0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>rawCentroidInverse Z t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v D j)) →
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
    Nonempty (PhysicalPairInitialPacket (fun t=>W (τ t)) W0 o A (fun t=>Z (τ t)) good (fun t=>s (τ t)) K S v) := by
  intro N cw cv shr gc xc sm gs xs cap
  obtain ⟨l,lp,lm,lz,la⟩ := opposite_pair_positive_simplex_data (fun i=>v (A i)) c cp first_pos rel
  obtain ⟨τ,ts,r,p,rho,po,pc,pi,h,α,lam,LA,ap,am,LA0,LAi,LAl,lamP,lamL,denP,density,yl,orth,
    a,a0,aL,ext,e,bc,e0,eL,bc0,bcL,ax,coef,L,q,L0,wL,qL,mass,nrm,qOrth⟩ :=
    physical_simplex_owner_compact_exact_packet (k:=1) W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Q0 S0 G0
      ω v (fun i=>v (A i)) l lp lm lz la (fun i=>cv _ (ag i)) cw cv shr gc xc sm gs xs cap
  have TL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H τ ts
  have inv := heavy_inverse_per_source_weight (fun t i=>rawCentroidInverse Z (τ t) (A i)) α lam l
    (fun t i=>compact_weight_positive _ _) ap lamP lp (fun i=>by
      have H:=cw _ (ag i);rw [az] at H;exact TL _ _ H) lamL density
  let Y := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t)) (Z (τ t) (A 1))
  let scale := -(1/c)
  let E := fun t j=>scale*(rawCentroidInverse Z (τ t) (A 1)*Y t j)
  have cancel j : scale*v (A 1) j=v (A 0) j := by
    have C := div_mul_cancel (a:=1) (show c≠0 by grind only)
    rw [rel]
    dsimp [scale]
    grind only
  have EL j : RealConverges (fun t=>E t j) (v (A 0) j) := by
    have H := limit_mul _ _ _ _ (limit_const scale) (TL _ _ (yl (1:Fin 2) j))
    rwa [cancel j] at H
  have Et t : dot (E t) (orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t))
      (coordinates (fun i=>Z (τ t) (A i)) (α t)))=0 := by
    have H := orth t (0:Fin 1)
    change dot (fun j=>rawCentroidInverse Z (τ t) (A 1)*Y t j) _=0 at H
    unfold E
    rw [dot_scale_left_real,H,AwgnFieldToolkit.mul_zero]
  have qO : dot (v (A 0)) q=0 := by
    have H:=qOrth (0:Fin 1)
    change dot (v (A 1)) q=0 at H
    have V : v (A 0)=(fun j=>scale*v (A 1) j) := (funext cancel).symm
    rw [V,dot_scale_left_real,H,AwgnFieldToolkit.mul_zero]
  exact ⟨τ,ts,⟨⟨r,p,rho,po,pc,pi,fun t=>h (τ t),α,ap,am,LA,LA0,LAi,LAl,inv,E,EL,Et,
    a,a0,aL,ext,e,e0,eL,ax,bc,bc0,bcL,coef,L,q,L0,wL,qL,mass,nrm,qO⟩⟩⟩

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
