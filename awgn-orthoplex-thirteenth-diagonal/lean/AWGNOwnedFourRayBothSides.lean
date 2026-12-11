import AWGNOwnedFourRaySideAssemble
import AWGNWeightedFourMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent dot_comm dot_coordinates IndexedRank OriginData orthogBlocks)

theorem owned_four_both_sides_from_balance {m d n f : Nat}
    {V0 : Fin m→Fin d→R} {L} {O : OriginData V0 L} (C : IndexedRank V0 O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X0 : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X0 t i j) (V0 i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m)
    (A B : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ab : ∀ i j,A i≠B j) (af : ∀ i j,A i≠F j)
    (bf : ∀ i j,B i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ret : CentroidBlock m→Fin (f+2))
    (ra : ∀ i,ret (A i)=0) (rb : ∀ i,ret (B i)=(0:Fin (f+1)).succ)
    (rf : ∀ i,ret (F i)=i.succ.succ)
    (α β : Nat→Fin 2→R) (α0 : ∀ t i,0≤α t i) (β0 : ∀ t i,0≤β t i)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (LA LB s : Nat→R) (M K S G H Q : R)
    (s0 : ∀ t,0≤s t) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (la0 : ∀ t,0≤LA t) (lb0 : ∀ t,0≤LB t) (M0 : 0≤M)
    (EA EB : Nat→Fin d→R) (ea eb : Fin d→R) (fin0 : Fin f→Fin d→R) (limN : Fin f→R)
    (eL : ∀ j,RealConverges (fun t=>EA t j) (ea j))
    (bL : ∀ j,RealConverges (fun t=>EB t j) (eb j))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let X := centroidCodeScaled X0 T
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
    (∀ t i j,dot (X t (B i)) (X t (F j))≤K) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (X t (o i)) (X t (o j)))) →
    (∀ t i Z,Z∈centroidBlocks C→o i≠Z→realAbs (dot (W t i) (X t Z))≤(S*s t)*(K-dot (X t (o i)) (X t Z))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t i Z,Z∈centroidBlocks C→realAbs (dot (X t Z) (W t i))≤(Q*s t)*N t Z*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t,dot (ar t) (br t)=0) →
    (∀ t,∃ c:R,ar t=(fun j=>c*EB t j)) →
    DivergesPositively (fun t=>β t 0*dot (EB t) (pr t (B 0))) →
    (∀ t,∃ c:R,br t=(fun j=>c*EA t j)) →
    DivergesPositively (fun t=>α t 0*dot (EA t) (pr t (A 0))) →
    (∀ i j,RealConverges (fun t=>pr t (F i) j) (fin0 i j)) →
    (∀ i,RealConverges (fun t=>N t (F i)) (limN i)) →
    (∀ i j,RealConverges (fun t=>dot (X t (F i)) (X t (F j))) 0) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+2:Nat):R)*((f+2:Nat):R)-((f+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X0 t) := by
  intro X N U V ar br pr P Qb smallA smallB smallN la lb balA balB free upper finiteA finiteB sg sm cg cm small
    ort lineA ampB lineB ampA limF limN' zz
  have left := owned_four_side_from_balance W hW o X A B F ab af _ am bm fm α β α0 β0 α1 β1
    LA LB s M K S G H Q s0 S0 G0 H0 Q0 la0 lb0 M0 EB eb fin0 limN bL
    smallA smallB smallN la lb balA balB free upper finiteA sg sm cg cm small ort lineA ampB limF limN'
  have la' : RealConverges (fun t=>s t*s t*(Q*finSum (fun i=>α t i*N t (A i)))*LA t) 0 := by
    apply half_converging_balanced_coefficient
    have E : (fun t=>2*(s t*s t*(Q*finSum (fun i=>α t i*N t (A i)))*LA t))=
        (fun t=>s t*s t*P t*LA t) := by funext t;dsimp [P];grind only
    rwa [E]
  have lb' : RealConverges (fun t=>s t*s t*(2*(Q*finSum (fun i=>β t i*N t (B i))))*LB t) 0 := by
    have J := limit_mul _ _ _ _ (limit_const (2:R)) lb
    rw [AwgnFieldToolkit.mul_zero] at J
    have E : (fun t=>2*(s t*s t*Qb t*LB t))=
        (fun t=>s t*s t*(2*(Q*finSum (fun i=>β t i*N t (B i))))*LB t) := by funext t;dsimp [Qb];grind only
    rwa [E] at J
  have right := owned_four_side_from_balance W hW o X B A F (fun i j=>Ne.symm (ab j i)) bf _ bm am fm β α β0 α0 β1 α1
    LB LA s M K S G H Q s0 S0 G0 H0 Q0 lb0 la0 M0 EA ea fin0 limN eL
    smallB smallA smallN lb' la' balB balA (fun t i b a=>free t i a b)
    (fun t i j=>by rw [dot_comm];exact upper t j i) finiteB sg sm cg cm small
    (fun t=>(dot_comm (br t) (ar t)).trans (ort t)) lineB ampA limF limN'
  exact weighted_four_macro_energy C hfull reg ho X0 hX T A B F am bm fm ret ra rb rf α β α0 β0 α1 β1
    φ φ0 φ1 left.1 left.2 right.2 zz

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
