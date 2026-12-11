import AWGNOppositeProjectionPreparation
import AWGNSpanningWeightedZeroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem spanning_owned_after_geometry {m d n k a : Nat} (ha : 0<a)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (owner : Fin n→CentroidBlock m)
    (A : Fin a→CentroidBlock m) (F : Fin k→CentroidBlock m) (disj : ∀ i j,A i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (α : Nat→Fin a→R) (LA s : Nat→R) (M K S G H Q : R)
    (s0 : ∀ t,0≤s t) (sl : RealConverges s 0) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (la0 : ∀ t,0≤LA t) (M0 : 0≤M)
    (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    let Z := centroidCodeScaled X T
    let prof := fun t B=>centroidRawProfile (Z t B)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let P := fun t=>2*(Q*finSum (fun i=>α t i*prof t (A i)))
    (∀ i,RealConverges (fun t=>s t*prof t (A i)) 0) →
    RealConverges (fun t=>s t*s t*P t*LA t) 0 →
    (∀ t i,prof t (A i)≤LA t*α t i) →
    (∀ t j,prof t (F j)≤M) →
    (∀ t j,(∀ i,owner j≠A i)→prof t (owner j)≤M) →
    (∀ t i j,dot (Z t (A i)) (Z t (F j))≤K) →
    (∀ t i j,owner i≠owner j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (owner i)) (Z t (owner j)))) →
    (∀ t i j,owner j≠A i→realAbs (dot (W t j) (Z t (A i)))≤(S*s t)*(K-dot (Z t (owner j)) (Z t (A i)))) →
    (∀ t i j,owner i≠F j→realAbs (dot (W t i) (Z t (F j)))≤(S*s t)*(K-dot (Z t (owner i)) (Z t (F j)))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*prof t (owner i)*prof t (owner j)) →
    (∀ t i j,realAbs (dot (Z t (A i)) (W t j))≤(Q*s t)*prof t (A i)*prof t (owner j)) →
    (∀ t i j,realAbs (dot (Z t (F i)) (W t j))≤(Q*s t)*prof t (F i)*prof t (owner j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>prof t (owner i)*prof t (owner i))≤1/2) →
    (∀ t i,dot (orthogonalResidual (W t) (hW t) (U t))
        (orthogonalResidual (W t) (hW t) (Z t (F i)))=0) →
    (∀ i j,RealConverges (fun t=>dot (Z t (F i)) (Z t (F j))) 0) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((k+1:Nat):R)*((k+1:Nat):R)-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z prof U P ls lp bal bnd free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small norm fin
  let a' := fun t=>s t*s t*P t*((n:R)*LA t)
  let b' := fun t=>s t*s t*(Q*M)*((n:R)*M)
  let r' := fun t=>H*(s t*s t)*((n:R)*(M*M))
  let f' := fun t=>s t*s t*P t*(Q*M)*((n:R)*(M*M))
  let aa := fun t=>S*a' t+2*b' t*(S+G*a' t)
  let bb := fun t=>f' t*(1+2*r' t)
  have P0 t : 0≤P t := mul_nonneg (by grind) (mul_nonneg Q0
    (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (α0 t i) (centroid_raw_profile_nonneg _))))
  have la : RealConverges a' 0 := by
    have Q := limit_mul _ _ _ _ (limit_const (n:R)) lp
    rw [AwgnFieldToolkit.mul_zero] at Q
    have Eq : (fun t=>(n:R)*(s t*s t*P t*LA t))=a' := by funext t;dsimp [a'];grind only
    rwa [Eq] at Q
  have ls2 : RealConverges (fun t=>s t*s t) 0 := by
    have Q := limit_mul _ _ _ _ sl sl
    rwa [AwgnFieldToolkit.mul_zero] at Q
  have lb : RealConverges b' 0 := by
    have J := limit_mul _ _ _ _ ls2 (limit_const ((Q*M)*((n:R)*M)))
    rw [AwgnFieldToolkit.zero_mul] at J
    have Eq : (fun t=>s t*s t*((Q*M)*((n:R)*M)))=b' := by funext t;dsimp [b'];grind only
    rwa [Eq] at J
  have lr : RealConverges r' 0 := by
    have Q := limit_mul _ _ _ _ ls2 (limit_const (H*((n:R)*(M*M))))
    rw [AwgnFieldToolkit.zero_mul] at Q
    have Eq : (fun t=>s t*s t*(H*((n:R)*(M*M))))=r' := by funext t;dsimp [r'];grind only
    rwa [Eq] at Q
  have αle t i : α t i≤1 := by
    have J := finite_sum_entry_le (α t) (α0 t) i
    rwa [α1 t] at J
  have sumlim := limit_finSum (fun t i=>s t*prof t (A i)) (fun _=>(0:R)) ls
  rw [AwgnFieldProjection.finSum_zero] at sumlim
  have psmall : RealConverges (fun t=>s t*P t) 0 := by
    have Ql := limit_mul _ _ _ _ (limit_const (2*Q)) sumlim
    rw [AwgnFieldToolkit.mul_zero] at Ql
    apply nonnegative_squeeze_zero _ _ Ql
    · exact fun t=>mul_nonneg (s0 t) (P0 t)
    · intro t
      have J := AwgnFieldProjection.finSum_le (fun i=>α t i*(s t*prof t (A i)))
        (fun i=>s t*prof t (A i)) (fun i=>by
          have D := mul_le_mul_of_nonneg_right (αle t i) (mul_nonneg (s0 t) (centroid_raw_profile_nonneg (Z t (A i))))
          grind only)
      have K := mul_le_mul_of_nonneg_left J (mul_nonneg (show (0:R)≤2 by grind) Q0)
      have eq : (fun i=>α t i*(s t*prof t (A i)))=fun i=>s t*(α t i*prof t (A i)) := by
        funext i;grind only
      rw [eq,AwgnFieldProjection.finSum_scale] at K
      dsimp [P]
      grind only
  have lf : RealConverges f' 0 := by
    have Ql := limit_mul _ _ _ _ sl psmall
    rw [AwgnFieldToolkit.mul_zero] at Ql
    have J := limit_mul _ _ _ _ Ql (limit_const ((Q*M)*((n:R)*(M*M))))
    rw [AwgnFieldToolkit.zero_mul] at J
    have eq : (fun t=>s t*(s t*P t)*((Q*M)*((n:R)*(M*M))))=f' := by
      funext t;dsimp [f'];grind only
    rwa [eq] at J
  obtain ⟨al,bl⟩ := owned_projection_limit_envelope a' b' r' f' S G la lb lr lf
  have aaa t : 0≤aa t := by
    have n0 := nat_real_nonnegative n
    have s2 := mul_nonneg (s0 t) (s0 t)
    have aN : 0≤a' t := mul_nonneg (mul_nonneg s2 (P0 t)) (mul_nonneg n0 (la0 t))
    have bN : 0≤b' t := mul_nonneg (mul_nonneg s2 (mul_nonneg Q0 M0)) (mul_nonneg n0 M0)
    have X := mul_nonneg S0 aN
    have Y := mul_nonneg G0 aN
    have Z := mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) bN) (show 0≤S+G*a' t by grind only)
    dsimp [aa]
    grind only
  have bbb t : 0≤bb t := by
    have n0 := nat_real_nonnegative n
    have s2 := mul_nonneg (s0 t) (s0 t)
    have rN : 0≤r' t := mul_nonneg (mul_nonneg H0 s2) (mul_nonneg n0 (mul_nonneg M0 M0))
    have fN : 0≤f' t := mul_nonneg (mul_nonneg (mul_nonneg s2 (P0 t)) (mul_nonneg Q0 M0))
      (mul_nonneg n0 (mul_nonneg M0 M0))
    exact mul_nonneg fN (by grind only)
  have uc t j : dot (U t) (Z t (F j))≤K := by
    dsimp [U]
    rw [dot_comm,dot_coordinates]
    have J := AwgnFieldProjection.finSum_le
      (fun i=>α t i*dot (Z t (F j)) (Z t (A i))) (fun i=>K*α t i)
      (fun i=>by rw [dot_comm]; have P := mul_le_mul_of_nonneg_left (upper t i j) (α0 t i);grind only)
    rw [AwgnFieldProjection.finSum_scale,α1 t] at J
    grind only
  have err t j : realAbs (dot (U t) (Z t (F j))-0)≤aa t*(K-dot (U t) (Z t (F j)))+bb t := by
    rw [←norm]
    exact physical_owned_single_receiver_budget (W t) (hW t) owner (Z t) A (F j) (fun i=>disj i j)
      (α t) (LA t) M K (s t) S G H Q (s0 t) S0 G0 H0 Q0 (la0 t) M0 (α0 t) (α1 t)
      (bal t) (bnd t j) (free t) (fun i=>upper t i j) (gsharp t) (xsharp t) (fun i=>ysharp t i j)
      (gcoarse t) (xcoarse t) (ycoarse t j) (small t)
  have mix j : RealConverges (fun t=>dot (U t) (Z t (F j))) 0 := by
    have L := vanishing_projection_error_from_bounded_projected K 0 al bl aaa bbb (fun t=>uc t j)
      ⟨0,fun _ _=>AwgnFieldToolkit.le_refl⟩ (fun t=>err t j)
    have E : (fun t=>dot (U t) (Z t (F j))-0)=(fun t=>dot (U t) (Z t (F j))) := by funext t;grind only
    rwa [E] at L
  exact weighted_anchor_group_zero_lower ha C hfull reg ho X hX T A F am fm r ra rf α α0 α1 mix fin φ φ0 φ1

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
