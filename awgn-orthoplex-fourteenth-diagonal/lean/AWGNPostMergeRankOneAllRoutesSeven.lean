import AWGNPostMergeOneLineTerminalSevenResidual
import AWGNOpposedLineConvexRatio

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 9500000 in
theorem post_merge_rank_one_all_routes_seven {n k : Nat}
    (Raw Pr : Nat→Fin (k+1)→Fin (n+7)→R) (K : R)
    (s : Nat→Fin (k+1)→R) (g : Fin (k+1)→R)
    (V : Fin (k+1)→Fin (n+7)→R)
    (W : Fin n→Fin (n+7)→R) (E : Fin 6→Fin (n+7)→R)
    (WI : CoordinateIndependent W) (EI : CoordinateIndependent E)
    (WE : ∀ i j,dot (W i) (E j)=0)
    (VW : ∀ i j,dot (W j) (V i)=0) (VE : ∀ i j,dot (E j) (V i)=0)
    (kp : 0<k) (p : ∀ t i,0<s t i) (g0 : ∀ i,0≤g i)
    (nz : ∀ i,g i=0→∃ j,V i j≠0)
    (gL : ∀ i,RealConverges (fun t=>s t i) (g i))
    (vL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (V i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) :
    HasTargetDotEdges k Raw ∨
    ∃ i j,i≠j ∧ g i=0 ∧ g j=0 ∧
      (∃ r:R,0<r ∧ ∀ a,V i a+r*V j a=0) ∧ (∀ l,l≠i→l≠j→0<g l ∧ V l=(fun _=>0)) := by
  let test : Fin (n+7)→R := AwgnFieldProjection.basisVec 0
  have tp : 0<dot test test := by
    have L := basis_dot test (0:Fin (n+7))
    change dot test test=test 0 at L
    rw [L]
    dsimp [test,AwgnFieldProjection.basisVec]
    grind only
  obtain ⟨x,c,xp,eq⟩ := fixed_joined_references_force_common_line (n:=n) (h:=6) rfl W E WI EI WE V VW VE test tp
  have z i (h : g i=0) : c i≠0 := by
    intro bad
    obtain ⟨j,ne⟩ := nz i h
    exact ne (by rw [eq,bad,AwgnFieldToolkit.zero_mul])
  have lim i j : RealConverges (fun t=>s t i*Pr t i j) (c i*x j) := by rw [←eq];exact vL i j
  have cap i j (ne : i≠j) := (rel i j ne).1
  rcases compact_rank_one_family_routes Raw Pr K s g c x xp p g0 z gL lim rel with both|single|⟨i,j,ne,iz,jz,sg,other⟩
  · exact Or.inl (compact_line_limit_or_one_masked_target_edges Raw K (dot x x) (le_of_lt xp)
      (fun i=>c i/g i) cap (Or.inl both.2) kp)
  · obtain ⟨i,_,_,h⟩ := single
    exact Or.inl (compact_line_limit_or_one_masked_target_edges Raw K 0 AwgnFieldToolkit.le_refl
      (fun _=>0) cap (Or.inr ⟨i,h⟩) kp)
  · let r := -(c i/c j)
    have nonzero := z j jz
    have cancel : r*c j= -c i := by
      have H := AwgnFieldToolkit.div_mul_cancel (a:=c i) nonzero
      dsimp [r];grind only
    have rp : 0<r := by
      by_cases jpos : 0<c j
      · have ip : c i<0 := by
          by_cases h : c i<0
          · exact h
          · have H := AwgnFieldToolkit.mul_nonneg (show 0≤c i by grind only) (le_of_lt jpos)
            grind only
        have h := AwgnFieldToolkit.mul_pos (show 0< -c i by grind only) (inverse_positive_of_positive _ jpos)
        dsimp [r];grind only
      · have jn : 0< -c j := by grind only
        have ip : 0<c i := by
          by_cases h : 0<c i
          · exact h
          · have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -c i by grind only) (le_of_lt jn)
            grind only
        have h := AwgnFieldToolkit.mul_pos ip (inverse_positive_of_positive _ jn)
        have h' := AwgnFieldToolkit.div_mul_cancel (a:=c i) (show -c j≠0 by grind only)
        have eq : r=c i/(-c j) := by
          have H := congrArg (fun x:R=>x*(1/(-c j))) cancel
          grind only
        rw [eq]
        grind only
    refine Or.inr ⟨i,j,ne,iz,jz,⟨r,rp,fun l=>?_⟩,fun l ni nj=>?_⟩
    · rw [eq i,eq j]
      have H := congrArg (fun a:R=>a*x l) cancel
      grind only
    · obtain ⟨pg,cz⟩ := other l ni nj
      exact ⟨pg,funext (fun j=>by rw [eq l,cz,AwgnFieldToolkit.zero_mul])⟩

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
