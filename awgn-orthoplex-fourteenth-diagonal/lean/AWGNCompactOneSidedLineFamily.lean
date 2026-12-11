import AWGNOneSidedMacroLine
import AWGNBoundedAnyFamilyFullPolarCone

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

set_option maxHeartbeats 8500000 in
theorem compact_one_sided_line_family_routes {d k : Nat}
    (D : Fin d→R) (dp : 0<dot D D)
    (U P : Nat→Fin k→Fin d→R) (K : R)
    (w : Nat→Fin k→R) (Ω c : Fin k→R)
    (w0 : ∀ t i,0≤w t i) (Ω0 : ∀ i,0≤Ω i) (c0 : ∀ i,c i≤0)
    (wL : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (xL : ∀ i j,RealConverges (fun t=>w t i*P t i j) (c i*D j))
    (mass : ∀ i,Ω i=0→∃ j,c i*D j≠0)
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (P t i) (P t j)) K) :
    HasTargetDotEdges k U ∨
      ∃ i,Ω i=0 ∧ c i<0 ∧ ∀ j,j≠i→0<Ω j ∧ c j=0 ∧ (∀ a,RealConverges (fun t=>P t j a) 0) := by
  classical
  by_cases all : ∀ i,0<Ω i
  · left
    let r := fun i=>c i/Ω i
    have rn i : r i≤0 := by
      dsimp [r]
      have P:=mul_nonneg (show 0≤ -c i by have H:=c0 i;grind only)
        (le_of_lt (inverse_positive_of_positive _ (all i)))
      grind only
    have lim i j : RealConverges (fun t=>P t i j) (r i*D j) := by
      have L := recovery_limit_when_weight_positive _ _ _ _ (all i) (wL i) (xL i j)
      have eq : c i*D j/Ω i=r i*D j := by dsimp [r];grind only
      rwa [eq] at L
    have limdot i j (ne : i≠j) : RealConverges (fun t=>dot (U t i) (U t j))
        (dot (fun l=>r i*D l) (fun l=>r j*D l)) :=
      relative_score_tail_limit (rel i j ne) (limit_dot _ _ _ _ (lim i) (lim j))
    have E := target_dot_edges_of_compression U (fun _ (_ : Fin 0)=>0)
      (fun e=>dot (fun l=>r e.1*D l) (fun l=>r e.2*D l)) limdot (fun i j _=>by
        rw [show dot (fun _ : Fin 0=>(0:R)) (fun _=>0)=0 from AwgnFieldProjection.finSum_zero_size _,line_dot_product]
        have L := mul_nonneg (show 0≤ -r i by have H:=rn i;grind only)
          (show 0≤ -r j by have H:=rn j;grind only)
        have H := mul_nonneg (le_of_lt dp) L
        grind only)
    simpa only [Nat.sub_zero] using E
  · right
    obtain ⟨i,zero⟩ : ∃ i,Ω i=0 := by
      apply Classical.byContradiction
      intro no
      exact all (fun i=>by have H:=Ω0 i;have J:Ω i≠0:=fun e=>no ⟨i,e⟩;grind only)
    have cz i (z : Ω i=0) : c i≠0 := by
      obtain ⟨a,ha⟩ := mass i z
      intro Q
      exact ha (by rw [Q,AwgnFieldToolkit.zero_mul])
    have cn : c i<0 := by have A:=cz i zero;have B:=c0 i;grind only
    refine ⟨i,zero,cn,fun j ne=>?_⟩
    have cap := normalized_relative_pair_score_nonpositive _ (fun t=>P t i) (fun t=>P t j)
      (fun t=>w t i) (fun t=>w t j) K (Ω i) (Ω j) _ _ (rel _ _ (Ne.symm ne))
      (fun t=>w0 t i) (fun t=>w0 t j) (wL i) (wL j)
      (by rw [zero,AwgnFieldToolkit.zero_mul]) (xL i) (xL j)
    rw [line_dot_product] at cap
    have qj : c j=0 := by
      apply Classical.byContradiction
      intro no
      have J := mul_pos (mul_pos dp (show 0< -c i by grind only)) (show 0< -c j by have H:=c0 j;grind only)
      grind only
    have positive : 0<Ω j := by
      have H := Ω0 j
      have J : Ω j≠0 := fun e=>cz j e qj
      grind only
    refine ⟨positive,qj,fun a=>?_⟩
    have L := recovery_limit_when_weight_positive _ _ _ _ positive (wL j) (xL j a)
    simp only [qj,AwgnFieldToolkit.zero_mul] at L
    have eq : (0:R)/Ω j=0 := by
      have X := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) (show Ω j≠0 by grind only)
      have Y := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show Ω j≠0 by grind only)
      have Z := congrArg (fun a:R=>a*(1/Ω j)) X
      grind only
    rwa [eq] at L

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
