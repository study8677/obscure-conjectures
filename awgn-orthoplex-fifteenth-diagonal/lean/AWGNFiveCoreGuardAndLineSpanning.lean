import AWGNIndependentOrthogonalCons
import AWGNGuardFullNormalSpanning
import AWGNOneSidedMacroLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)

set_option maxHeartbeats 9000000 in
theorem five_core_guard_and_line_spanning_seven {n : Nat}
    (W0 : Fin n→Fin (n+7)→R) (E : Fin 5→Fin (n+7)→R)
    (D : Fin (n+7)→R) (q : Fin (n+7)→R)
    (wi : CoordinateIndependent W0) (ei : CoordinateIndependent E)
    (dp : 0<dot D D) (qp : 0<dot q q)
    (we : ∀ i j,dot (W0 i) (E j)=0) (wd : ∀ i,dot (W0 i) D=0) (ed : ∀ i,dot (E i) D=0)
    (wq : ∀ i,dot (W0 i) q=0) (eq : ∀ i,dot (E i) q=0) (dq : dot D q=0) :
    ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      dot D x=0→dot q x=0→x=(fun _=>0) := by
  let H₀ := joinVectors W0 E
  let Hd := joinVectors H₀ (fun _ : Fin 1=>D)
  let Q := fun _ : Fin 1=>q
  have hi0 : CoordinateIndependent H₀ := AwgnFieldProjection.independent_orthogonal_join _ _ wi ei we
  have hd j : dot (H₀ j) D=0 := Fin.addCases (motive:=fun j=>dot (H₀ j) D=0)
    (fun j=>by simpa only [H₀,joinVectors,Fin.addCases_left] using wd j)
    (fun j=>by simpa only [H₀,joinVectors,Fin.addCases_right] using ed j) j
  have hi : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join _ _ hi0
    (one_row_independent_of_positive _ dp) (fun i _=>hd i)
  have qi : CoordinateIndependent Q := one_row_independent_of_positive _ qp
  have hq (z : Fin (n+7)→R) (zw : ∀ i,dot (W0 i) z=0) (ze : ∀ i,dot (E i) z=0) (zd : dot D z=0) :
      ∀ i,dot (Hd i) z=0 := Fin.addCases (motive:=fun j=>dot (Hd j) z=0)
    (fun j=>Fin.addCases (motive:=fun j=>dot (Hd (Fin.castAdd 1 j)) z=0)
      (fun j=>by simpa only [Hd,H₀,joinVectors,Fin.addCases_left] using zw j)
      (fun j=>by simpa only [Hd,H₀,joinVectors,Fin.addCases_left,Fin.addCases_right] using ze j) j)
    (fun _=>by simpa only [Hd,joinVectors,Fin.addCases_right] using zd)
  have off (a b : Fin 1) (ne : a≠b) : dot (Q a) (Q b)≤0 := (ne (Subsingleton.elim _ _)).elim
  exact fun x xw xe xd xq=>full_normal_guard_orthogonal_zero Hd hi Q qi
    (fun i _=>hq q wq eq dq i) off x (hq x xw xe xd) (fun _=>xq)

theorem ordered_guard_opposed_probe_independent_seven {d : Nat}
    (A B D q : Fin d→R) (ap : 0<dot A A) (bp : 0<dot B B)
    (dp : 0<dot D D) (qp : 0<dot q q)
    (ab : dot A B=0) (ad : dot A D=0) (aq : dot A q=0)
    (bd : dot B D=0) (bq : dot B q=0) (dq : dot D q=0) :
    CoordinateIndependent (Fin.cases (motive:=fun _ : Fin 4=>Fin d→R) q
      (joinVectors (joinVectors (fun _ : Fin 1=>A) (fun _ : Fin 1=>D)) (fun _ : Fin 1=>B))) := by
  let L := joinVectors (fun _ : Fin 1=>A) (fun _ : Fin 1=>D)
  let M := joinVectors L (fun _ : Fin 1=>B)
  have li : CoordinateIndependent L := AwgnFieldProjection.independent_orthogonal_join _ _
    (one_row_independent_of_positive _ ap) (one_row_independent_of_positive _ dp) (fun _ _=>ad)
  have lb (i : Fin 2) : dot (L i) B=0 := Fin.addCases (motive:=fun i=>dot (L i) B=0)
    (fun _=>by simpa only [L,joinVectors,Fin.addCases_left] using ab)
    (fun _=>by simpa only [L,joinVectors,Fin.addCases_right,dot_comm D B] using bd) i
  have mi : CoordinateIndependent M := AwgnFieldProjection.independent_orthogonal_join _ _ li
    (one_row_independent_of_positive _ bp) (fun i _=>lb i)
  have mq (i : Fin 3) : dot q (M i)=0 := Fin.addCases (motive:=fun i=>dot q (M i)=0)
    (fun j=>Fin.addCases (motive:=fun j=>dot q (M (Fin.castAdd 1 j))=0)
      (fun _=>by simpa only [M,L,joinVectors,Fin.addCases_left,dot_comm q A] using aq)
      (fun _=>by simpa only [M,L,joinVectors,Fin.addCases_left,Fin.addCases_right,dot_comm q D] using dq) j)
    (fun _=>by simpa only [M,joinVectors,Fin.addCases_right,dot_comm q B] using bq) i
  exact independent_orthogonal_cons _ _ qp mi mq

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
