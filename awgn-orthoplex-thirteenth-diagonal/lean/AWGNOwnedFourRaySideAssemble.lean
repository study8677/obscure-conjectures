import AWGNPhysicalFiniteEnvelope
import AWGNOwnedFourRayGeometry
import AWGNOwnedProjectionLimitEnvelope
import AWGNPhysicalGroupReceiverBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent dot_comm dot_coordinates)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem owner_average_profile_nonnegative {a : Nat} (N u : Fin a→R)
    (n0 : ∀ i,0≤N i) (u0 : ∀ i,0≤u i) : 0≤finSum (fun i=>u i*N i) :=
  AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (u0 i) (n0 i))

theorem owner_average_profile_scaled_small {a : Nat} (N u : Nat→Fin a→R) (s : Nat→R)
    (n0 : ∀ t i,0≤N t i) (u0 : ∀ t i,0≤u t i) (ss : ∀ t,0≤s t)
    (mass : ∀ t,finSum (u t)=1) (hs : ∀ i,RealConverges (fun t=>s t*N t i) 0) :
    RealConverges (fun t=>s t*finSum (fun i=>u t i*N t i)) 0 := by
  have P := limit_finSum (fun t i=>s t*N t i) (fun _=>(0:R)) hs
  rw [AwgnFieldProjection.finSum_zero] at P
  apply nonnegative_squeeze_zero _ _ P
  · exact fun t=>mul_nonneg (ss t) (owner_average_profile_nonnegative (N t) (u t) (n0 t) (u0 t))
  · intro t
    have H := AwgnFieldProjection.finSum_le
      (fun i=>u t i*(s t*N t i)) (fun i=>s t*N t i) (fun i=>by
        have Q := finite_sum_entry_le (u t) (u0 t) i
        rw [mass] at Q
        have P := mul_le_mul_of_nonneg_right Q (mul_nonneg (ss t) (n0 t i))
        grind only)
    have Eq : (fun i=>u t i*(s t*N t i))=fun i=>s t*(u t i*N t i) := by funext i;grind only
    rwa [Eq,AwgnFieldProjection.finSum_scale] at H

theorem owned_four_side_from_balance {m d n f : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m) (X : Nat→CentroidBlock m→Fin d→R)
    (A B : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ab : ∀ i j,A i≠B j) (af : ∀ i j,A i≠F j)
    (sel : CentroidBlock m→Prop) (am : ∀ i,sel (A i)) (bm : ∀ i,sel (B i)) (fm : ∀ i,sel (F i))
    (α β : Nat→Fin 2→R) (α0 : ∀ t i,0≤α t i) (β0 : ∀ t i,0≤β t i)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (LA LB s : Nat→R) (M K S G H Q : R)
    (s0 : ∀ t,0≤s t) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (la0 : ∀ t,0≤LA t) (lb0 : ∀ t,0≤LB t) (M0 : 0≤M)
    (axis : Nat→Fin d→R) (axis0 : Fin d→R) (fin0 : Fin f→Fin d→R) (limN : Fin f→R)
    (axisL : ∀ j,RealConverges (fun t=>axis t j) (axis0 j)) :
    let N := fun t B=>centroidRawProfile (X t B)
    let U := fun t=>coordinates (fun i=>X t (A i)) (α t)
    let V := fun t=>coordinates (fun j=>X t (B j)) (β t)
    let ar := fun t=>orthogonalResidual (W t) (hW t) (U t)
    let br := fun t=>orthogonalResidual (W t) (hW t) (V t)
    let pr := fun t C=>orthogonalResidual (W t) (hW t) (X t C)
    let P := fun t=>2*(Q*finSum (fun i=>α t i*N t (A i)))
    let Qb := fun t=>Q*finSum (fun i=>β t i*N t (B i))
    (∀ i,RealConverges (fun t=>s t*N t (A i)) 0) →
    (∀ i,RealConverges (fun t=>s t*N t (B i)) 0) →
    (∀ i,RealConverges (fun t=>s t*N t (o i)) 0) →
    RealConverges (fun t=>s t*s t*P t*LA t) 0 →
    RealConverges (fun t=>s t*s t*Qb t*LB t) 0 →
    (∀ t i,N t (A i)≤LA t*α t i) → (∀ t i,N t (B i)≤LB t*β t i) →
    (∀ t j,(∀ i,o j≠A i)→(∀ i,o j≠B i)→N t (o j)≤M) →
    (∀ t i j,dot (X t (A i)) (X t (B j))≤K) →
    (∀ t i j,dot (X t (A i)) (X t (F j))≤K) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (X t (o i)) (X t (o j)))) →
    (∀ t i C,sel C→o i≠C→realAbs (dot (W t i) (X t C))≤(S*s t)*(K-dot (X t (o i)) (X t C))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t i C,sel C→realAbs (dot (X t C) (W t i))≤(Q*s t)*N t C*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t,dot (ar t) (br t)=0) →
    (∀ t,∃ c:R,ar t=(fun j=>c*axis t j)) →
    DivergesPositively (fun t=>β t 0*dot (axis t) (pr t (B 0))) →
    (∀ i j,RealConverges (fun t=>pr t (F i) j) (fin0 i j)) →
    (∀ i,RealConverges (fun t=>N t (F i)) (limN i)) →
    RealConverges (fun t=>dot (U t) (V t)) 0 ∧
        ∀ i,RealConverges (fun t=>dot (U t) (X t (F i))) 0 := by
  intro N U V ar br pr P Qb smallA smallB smallN la lb balA balB free upper finiteUpper sg sm cg cm small orth line amp limF limN'
  let E := fun t=>K-dot (U t) (V t)
  let a' := fun t=>s t*s t*P t*((n:R)*LA t)
  let b' := fun t=>s t*s t*Qb t*((n:R)*LB t)
  let r' := fun t=>H*(s t*s t)*((n:R)*finSum (fun i=>N t (o i)*N t (o i)))
  let f' := fun t=>s t*s t*P t*Qb t*((n:R)*(M*M))
  let ac := fun t=>S*a' t+2*b' t*(S+G*a' t)
  let bc := fun t=>f' t*(1+2*r' t)
  have Na t C : 0≤N t C := centroid_raw_profile_nonneg _
  have pc t : 0≤P t := mul_nonneg (by grind)
    (mul_nonneg Q0 (owner_average_profile_nonnegative _ _ (fun i=>Na t (A i)) (α0 t)))
  have qc t : 0≤Qb t := mul_nonneg Q0 (owner_average_profile_nonnegative _ _ (fun i=>Na t (B i)) (β0 t))
  have az : RealConverges a' 0 := by
    have J := limit_mul _ _ _ _ (limit_const (n:R)) la
    rw [AwgnFieldToolkit.mul_zero] at J
    have eq : (fun t=>(n:R)*(s t*s t*P t*LA t))=a' := by funext t;dsimp [a'];grind only
    rwa [eq] at J
  have bz : RealConverges b' 0 := by
    have J := limit_mul _ _ _ _ (limit_const (n:R)) lb
    rw [AwgnFieldToolkit.mul_zero] at J
    have eq : (fun t=>(n:R)*(s t*s t*Qb t*LB t))=b' := by funext t;dsimp [b'];grind only
    rwa [eq] at J
  have rz : RealConverges r' 0 := by
    have L := limit_finSum (fun t i=>(s t*N t (o i))*(s t*N t (o i))) (fun _=>(0:R)*0)
      (fun i=>limit_mul _ _ _ _ (smallN i) (smallN i))
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] at L
    have J := limit_mul _ _ _ _ (limit_const (H*(n:R))) L
    rw [AwgnFieldToolkit.mul_zero] at J
    have eq : (fun t=>(H*(n:R))*finSum (fun i=>(s t*N t (o i))*(s t*N t (o i))))=r' := by
      funext t
      have F : (fun i=>(s t*N t (o i))*(s t*N t (o i)))=
          (fun i=>(s t*s t)*(N t (o i)*N t (o i))) := by funext i;grind only
      rw [F,AwgnFieldProjection.finSum_scale]
      dsimp [r']
      grind only
    rwa [eq] at J
  have fz : RealConverges f' 0 := by
    have uA := owner_average_profile_scaled_small (fun t i=>N t (A i)) α s (fun t i=>Na t (A i)) α0 s0 α1 smallA
    have uB := owner_average_profile_scaled_small (fun t i=>N t (B i)) β s (fun t i=>Na t (B i)) β0 s0 β1 smallB
    have L := limit_mul _ _ _ _ uA uB
    rw [AwgnFieldToolkit.mul_zero] at L
    have J := limit_mul _ _ _ _ (limit_const ((2*Q)*Q*((n:R)*(M*M)))) L
    rw [AwgnFieldToolkit.mul_zero] at J
    have eq : (fun t=>((2*Q)*Q*((n:R)*(M*M)))*
      ((s t*finSum (fun i=>α t i*N t (A i)))*(s t*finSum (fun i=>β t i*N t (B i)))))=f' := by
      funext t;dsimp [f',P,Qb];grind only
    rwa [eq] at J
  obtain ⟨az',bz'⟩ := owned_projection_limit_envelope a' b' r' f' S G az bz rz fz
  have an t : 0≤a' t := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (pc t))
    (mul_nonneg (nat_real_nonnegative n) (la0 t))
  have bn t : 0≤b' t := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (qc t))
    (mul_nonneg (nat_real_nonnegative n) (lb0 t))
  have rn t : 0≤r' t := mul_nonneg (mul_nonneg H0 (mul_nonneg (s0 t) (s0 t)))
    (mul_nonneg (nat_real_nonnegative n) (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (Na t _) (Na t _))))
  have fn t : 0≤f' t := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (pc t)) (qc t))
    (mul_nonneg (nat_real_nonnegative n) (mul_nonneg M0 M0))
  have an' t : 0≤ac t := by
    have A := mul_nonneg S0 (an t)
    have B := mul_nonneg G0 (an t)
    have C := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) (bn t)) (show 0≤S+G*a' t by grind only)
    dsimp [ac]
    grind only
  have bn' t : 0≤bc t := mul_nonneg (fn t) (by have J:=rn t;grind only)
  have ucap t C (cp : ∀ i,dot (X t (A i)) (X t C)≤K) : dot (U t) (X t C)≤K := by
    dsimp [U]
    rw [dot_comm,dot_coordinates]
    have J := AwgnFieldProjection.finSum_le (fun i=>α t i*dot (X t C) (X t (A i))) (fun i=>K*α t i)
      (fun i=>by rw [dot_comm]; have P := mul_le_mul_of_nonneg_left (cp i) (α0 t i);grind only)
    rw [AwgnFieldProjection.finSum_scale,α1 t] at J
    grind only
  have bc0 t j : dot (U t) (X t (B j))≤K := ucap t (B j) (fun i=>upper t i j)
  have fc0 t j : dot (U t) (X t (F j))≤K := ucap t (F j) (fun i=>finiteUpper t i j)
  have capAB t : dot (U t) (V t)≤K := by
    dsimp [V]
    rw [dot_coordinates]
    have J := AwgnFieldProjection.finSum_le (fun i=>β t i*dot (U t) (X t (B i))) (fun i=>K*β t i)
      (fun i=>by have P:=mul_le_mul_of_nonneg_left (bc0 t i) (β0 t i);grind only)
    rw [AwgnFieldProjection.finSum_scale,β1 t] at J
    grind only
  have group t := physical_owned_group_and_receiver_budget (W t) (hW t) o (X t) A B ab
    (α t) (β t) 0 (LA t) (LB t) M K (s t) S G H Q (s0 t) S0 G0 H0 Q0 (la0 t) (lb0 t) M0
    (α0 t) (α1 t) (β0 t) (β1 t) (balA t) (balB t) (free t) (upper t)
    (sg t) (fun i j=>sm t j (A i) (am i)) (fun i j=>sm t i (B j) (bm j)) (cg t)
    (fun i j=>cm t j (A i) (am i)) (fun i j=>cm t j (B i) (bm i)) (small t)
  have cross t : realAbs (dot (U t) (V t)-0)≤ac t*(K-dot (U t) (V t))+bc t := by
    have P := (group t).1
    change realAbs (dot (U t) (V t)-dot (ar t) (br t))≤_ at P
    rwa [orth] at P
  have ul : RealConverges (fun t=>dot (U t) (V t)) 0 := by
    have P := vanishing_projection_error_from_bounded_projected K 0 az' bz' an' bn' capAB
      ⟨0,fun _ _=>AwgnFieldToolkit.le_refl⟩ cross
    have eq : (fun t=>dot (U t) (V t)-0)=(fun t=>dot (U t) (V t)) := by funext t;grind only
    rwa [eq] at P
  have eL : RealConverges E K := by
    have P := limit_sub _ _ _ _ (limit_const K) ul
    rw [show K-0=K by grind only] at P
    exact P
  let J := fun t=>2*b' t*(S+G*a' t)*E t+bc t
  have Jl : RealConverges J 0 := by
    have A := limit_mul _ _ _ _ (limit_const G) az
    rw [AwgnFieldToolkit.mul_zero] at A
    have B := limit_add _ _ _ _ (limit_const S) A
    rw [AwgnFieldToolkit.add_zero] at B
    have D := limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_const (2:R)) bz) B
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul] at D
    have C := limit_mul _ _ _ _ D eL
    rw [AwgnFieldToolkit.zero_mul] at C
    have RR := limit_add _ _ _ _ C bz'
    rwa [AwgnFieldToolkit.zero_add] at RR
  have J0 t : 0≤J t := by
    have A := mul_nonneg G0 (an t)
    have B := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) (bn t)) (show 0≤S+G*a' t by grind only)
    have C := mul_nonneg B (show 0≤E t by dsimp [E];have H:=capAB t;grind only)
    have D := bn' t
    dsimp [J];grind only
  have cL : RealConverges (fun t=>S*a' t) 0 := by
    have P := limit_mul _ _ _ _ (limit_const S) az
    rwa [AwgnFieldToolkit.mul_zero] at P
  have bL i : RealConverges (fun t=>N t (F i)*J t) 0 := by
    have P := limit_mul _ _ _ _ (limN' i) Jl
    rwa [AwgnFieldToolkit.mul_zero] at P
  have fe t i : realAbs (dot (U t) (X t (F i))-dot (ar t) (pr t (F i)))≤
      (S*a' t)*(K-dot (U t) (X t (F i)))+N t (F i)*J t :=
    physical_owned_finite_envelope_budget (W t) (hW t) o (X t) A B ab
      (α t) (β t) (F i) (LA t) (LB t) M K (s t) S G H Q (s0 t) S0 G0 H0 Q0 (la0 t) (lb0 t) M0
      (α0 t) (α1 t) (β0 t) (β1 t) (balA t) (balB t) (free t) (upper t) (sg t)
      (fun i j=>sm t j (A i) (am i)) (fun j=>sm t j (F i) (fm i)) (fun j=>af j i) (fun j=>finiteUpper t j i)
      (cg t) (fun i j=>cm t j (A i) (am i)) (fun j=>cm t j (F i) (fm i)) (small t)
  have result i := weighted_cross_normalized_side_limit ar axis (fun t=>pr t (B 0))
    (fun t (_ : Fin 1)=>pr t (F i)) (fun t=>β t 0) axis0 (fun _=>fin0 i) K
    (fun t=>dot (U t) (V t)) (fun t=>dot (U t) (X t (B 0))) ac bc
    (fun t=>S*a' t) (fun t=>N t (F i)*J t) (fun t _=>dot (U t) (X t (F i)))
    line axisL (fun _=>limF i) amp az' bz' cL (bL i)
    an' bn' (fun t=>mul_nonneg S0 (an t)) (fun t=>mul_nonneg (Na t _) (J0 t))
    (fun t=>⟨β0 t 0,by have RR:=finite_sum_entry_le (β t) (β0 t) (0:Fin 2);rwa [β1 t] at RR⟩)
    capAB (fun t=>bc0 t 0) (fun t _=>fc0 t i)
    (fun t=>receiver_gap_dominated_by_group (U t) (fun j=>X t (B j)) (β t) 0 K (β0 t) (β1 t) (bc0 t))
    cross (fun t=>(group t).2) (fun t _=>fe t i)
  exact ⟨ul,fun i=>(result i).2.2 0⟩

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
