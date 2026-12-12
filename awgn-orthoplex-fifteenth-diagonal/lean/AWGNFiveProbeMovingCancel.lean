import AWGNFiveProbeCover
import AWGNManyAtomPartialPhysicalCancel
import AWGNIndependentOrthogonalCons
import AWGNRetunedMergeInheritsActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)


set_option maxHeartbeats 22000000 in
theorem five_probe_moving_cancel {a h d : Nat}
    (E : Fin h→Fin d→R) (q v w z x : Fin d→R)
    (EInd : CoordinateIndependent E)
    (VI : CoordinateIndependent (fiveProbeBasis q v w z x))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0) (Ez : ∀ i,dot (E i) z=0) (Ex : ∀ i,dot (E i) x=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 5→Fin d→R)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (κ g u I J S L : Nat→R) (β : Nat→Fin 5→R)
    (κp : ∀ t,0<κ t) (gp : ∀ t,0<g t) (_up : ∀ t,0<u t) (_Ip : ∀ t,0<I t) (_Jp : ∀ t,0<J t) (_Sp : ∀ t,0<S t) (_Lp : ∀ t,0<L t)
    (ap : ∀ t i,0<α t i) (_bp : ∀ t i,0<β t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*B t 1 j) (v j))
    (wL : ∀ j,RealConverges (fun t=>J t*B t 2 j) (w j))
    (zL : ∀ j,RealConverges (fun t=>S t*B t 3 j) (z j))
    (x₄L : ∀ j,RealConverges (fun t=>L t*B t 4 j) (x j))
    (c : R) (cp : 0<c)
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (-(c*q j)))
    (_fineI : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (_fineJ : RealConverges (fun t=>J t/(u t*β t 2)) 0)
    (_fineS : RealConverges (fun t=>S t/(u t*β t 3)) 0)
    (_fineL : RealConverges (fun t=>L t/(u t*β t 4)) 0)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C) :
    let C := fun t=>fiveProbeCover (fun j=>u t*coordinates (B t) (β t) j)
      (fun j=>I t*B t 1 j) (fun j=>J t*B t 2 j) (fun j=>S t*B t 3 j) (fun j=>L t*B t 4 j)
    ∃ N : Nat,∃ θ : Nat→Fin a→R,∃ b' : Nat→Fin 5→R,
      (∀ t i,0<θ t i ∧ α (t+N) i≤2*θ t i ∧ θ t i≤2*α (t+N) i) ∧
      (∀ t i,0<b' t i) ∧ (∀ i,RealConverges (fun t=>κ (t+N)*b' t i/(1:R)) (c/5)) ∧
      (∀ t i,dot (joinVectors E (fiveProbeCover q v w z x) i)
        (fun j=>coordinates (A (t+N)) (θ t) j+coordinates (C (t+N)) (b' t) j)=0) := by
  intro C
  let V := fiveProbeCover q v w z x
  have EI : CoordinateIndependent (joinVectors E V) := AwgnFieldProjection.independent_orthogonal_join E V EInd
    (five_probe_independent q v w z x VI) (fun i j=>(dot_comm _ _).trans
      ((five_probe_orthogonal_iff q v w z x (E i)).2
        ⟨(dot_comm _ _).trans (Eq i),(dot_comm _ _).trans (Ev i),(dot_comm _ _).trans (Ew i),
          (dot_comm _ _).trans (Ez i),(dot_comm _ _).trans (Ex i)⟩ j))
  have VL i j : RealConverges (fun t=>(1:R)*C t i j) (V i j) := by
    rcases five_probe_index_cases i with e|e|e|e|e <;> subst i
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+I t*B t 1 j)) (q j+v j)
      simpa only [Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (vL j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+J t*B t 2 j)) (q j+w j)
      simpa only [Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (wL j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+S t*B t 3 j)) (q j+z j)
      simpa only [Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (zL j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+L t*B t 4 j)) (q j+x j)
      simpa only [Lean.Grind.Semiring.one_mul] using limit_add _ _ _ _ (qL j) (x₄L j)
    · change RealConverges (fun t=>(1:R)*(u t*coordinates (B t) (β t) j+ -(I t*B t 1 j)+
        -(J t*B t 2 j)+ -(S t*B t 3 j)+ -(L t*B t 4 j))) (q j+ -v j+ -w j+ -z j+ -x j)
      simpa only [Lean.Grind.Semiring.one_mul] using
        limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ (qL j)
          (limit_neg _ _ (vL j))) (limit_neg _ _ (wL j))) (limit_neg _ _ (zL j))) (limit_neg _ _ (x₄L j))
  have anti : (fun j=> -(c*q j))=(fun j=> -(coordinates V (fun _=>c/5) j)) := by
    rw [show V=fiveProbeCover q v w z x from rfl,five_probe_balance]
  have rooms := many_atom_signed_room_refine D g κ α gp κp ap gap room
  obtain ⟨N,a',b',abox,bpos,bL,orth,_⟩ := moving_many_atom_partial_physical_cancel E V EI A C α D κ
    (fun _ _=>1) κp ap (fun _ _=>by grind only) EL VL (fun j=> -(c*q j)) (fun _=>c/5)
    (fun _=>(dual_positive_quantities_nonzero _ _ cp (show (0:R)<5 by grind only)).2.2.2)
    anti xL (fun j i=>⟨2,by grind only,(rooms j i).2⟩)
  exact ⟨N,a',b',abox,bpos,bL,orth⟩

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
