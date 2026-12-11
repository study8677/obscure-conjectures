import AWGNMultistageRegularFullHead
import AWGNMultistageRegularFreeRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 5900000 in
theorem multistage_regular_joined_entry_assembly {a b d : Nat}
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (α α' : Nat→Fin a→R) (β : Nat→Fin b→R)
    (s g q : Nat→R) (z : Nat→Fin b→R) (NA : Nat→Fin a→R) (NB : Nat→Fin b→R)
    (K : R) (L C : Fin b→R) (v : Fin b→Fin d→R)
    (gp : ∀ t,0<g t) (qp : ∀ t,0<q t) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (zp : ∀ t i,0<z t i) (bp : ∀ t i,0<β t i) (cp : ∀ i,0<C i)
    (lo : ∀ t i,α t i≤2*α' t i) (hi : ∀ t i,α' t i≤2*α t i)
    (gap : RealConverges (fun t=>g t/q t) 0)
    (cap : ∀ t i j,dot (A t i) (B t j)≤K)
    (crossL : ∀ j,RealConverges (fun t=>q t*z t j*(K-dot (coordinates (A t) (α t)) (B t j))) (L j))
    (cal : ∀ j,RealConverges (fun t=>q t*β t j/z t j) (C j))
    (old : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (zl : ∀ j,RealConverges (fun t=>z t j) 0) (zroom : ∀ j,RealConverges (fun t=>s t/z t j) 0)
    (vL : ∀ i j,RealConverges (fun t=>z t i*B t i j) (v i j))
    (prev : ∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>α t i) (fun t=>α t j)
      (fun t=>NA t i) (fun t=>NA t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>α t i) (fun t=>α t j) (fun t=>K-dot (A t i) (A t j)))) :
    let X := fun t=>joinVectors (A t) (B t)
    let u : Nat→Fin (a+b)→R := fun t=>Fin.addCases (α' t) (β t)
    let N : Nat→Fin (a+b)→R := fun t=>Fin.addCases (NA t) (NB t)
    ∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j))) := by
  intro X u N
  have oldNew := multistage_regular_old_new_sharp A B α β s g q z K L C gp qp ap am zp bp cp gap cap crossL cal old zroom
  let P := fun i j=>i≠j→(NestedPairCoarseGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>N t i) (fun t=>N t j)) ∨
      (NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j) (fun t=>K-dot (X t i) (X t j)))
  have rescale (f h F H D : Nat→R) (low : ∀ t,f t≤2*F t) (high : ∀ t,H t≤2*h t)
      (C : NestedDirectedSharpGauges s f h D) : NestedDirectedSharpGauges s F H D :=
    nested_directed_sharp_common_rescale s f h F H D (fun _=>1) (1/2) 2
      (fun _=>by grind only) (by grind only) (by grind only) (fun t=>by
        have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (low t) (show (0:R)≤1/2 by grind only)
        grind only) (fun t=>by have M:=high t;grind only) C
  change ∀ i j,P i j
  refine Fin.addCases (motive:=fun i=>∀ j,P i j) ?_ ?_
  · intro i
    refine Fin.addCases (motive:=fun j=>P (Fin.castAdd b i) j) ?_ ?_
    · intro j ne
      have ne' : i≠j := fun e=>ne (congrArg (Fin.castAdd b) e)
      simp only [u,N,X,joinVectors,Fin.addCases_left] at *
      rcases prev i j ne' with C|S
      · exact Or.inl (nested_pair_coarse_common_rescale s _ _ _ _ _ _ (fun _=>1) (fun _=>by grind only)
          (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using lo t i)
          (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using hi t j) C)
      · exact Or.inr (rescale _ _ _ _ _ (fun t=>lo t i) (fun t=>hi t j) S)
    · intro j _
      simp only [u,N,X,joinVectors,Fin.addCases_left,Fin.addCases_right]
      exact Or.inr (rescale _ _ _ _ _ (fun t=>lo t i) (fun t=>by have H:=bp t j;grind only) (oldNew i j).1)
  · intro i
    refine Fin.addCases (motive:=fun j=>P (Fin.natAdd a i) j) ?_ ?_
    · intro j _
      simp only [u,N,X,joinVectors,Fin.addCases_left,Fin.addCases_right]
      exact Or.inr (rescale _ _ _ _ _ (fun t=>by have H:=bp t i;grind only) (fun t=>hi t j) (oldNew j i).2)
    · intro j _
      simp only [u,N,X,joinVectors,Fin.addCases_right]
      exact Or.inr ((multistage_regular_new_new_sharp (fun t=>B t i) (fun t=>B t j) (v i) (v j)
        s q (fun t=>z t i) (fun t=>z t j) (fun t=>β t i) (fun t=>β t j) K (C i) (C j)
        qp (fun t=>zp t i) (fun t=>zp t j) (fun t=>bp t i) (fun t=>bp t j)
        (cp i) (cp j) (zl i) (zl j) (vL i) (vL j) (cal i) (cal j) (zroom i) (zroom j)).1)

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
