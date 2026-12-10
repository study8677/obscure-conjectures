import AWGNSimplexSingletonCommonLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem fixed_line_gram {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (Ei : CoordinateIndependent E)
    (z : Fin k→Fin (h+1)→R) (zn : ∀ i j,dot (E j) (z i)=0)
    (y : Fin (h+1)→R) (yp : 0<dot y y) :
    ∃ x : Fin (h+1)→R,∃ c : Fin k→R,0<dot x x ∧ ∀ i j,z i j=c i*x j := by
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E Ei
  let c := fun i=>D (z i) 0
  have eq i j : dot (z i) (z j)=c i*c j := by
    rw [←pres _ _ (zn i)]
    unfold dot c
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  exact rank_one_gram_common_vectors z c eq y yp

theorem coordinate_size_zero {d : Nat} : coordSize (fun _ : Fin d=>(0:R))=0 := by
  simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]

set_option maxHeartbeats 2100000 in
theorem dual_macro_fixed_line_dispatch {h n : Nat}
    (E : Fin h→Fin (h+1)→R) (Ei : CoordinateIndependent E)
    (U V P Q : Nat→Fin (h+1)→R) (F : Nat→Fin n→Fin (h+1)→R)
    (w u : Nat→R) (A B K : R) (a b : Fin (h+1)→R) (f : Fin n→Fin (h+1)→R)
    (A0 : 0≤A) (B0 : 0≤B) (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t)
    (wl : RealConverges w A) (ul : RealConverges u B)
    (al : ∀ j,RealConverges (fun t=>w t*P t j) (a j))
    (bl : ∀ j,RealConverges (fun t=>u t*Q t j) (b j))
    (fl : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (an : ∀ j,dot (E j) a=0) (bn : ∀ j,dot (E j) b=0) (fn : ∀ i j,dot (E j) (f i)=0)
    (mA : A+coordSize a=1) (mB : B+coordSize b=1)
    (UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K)
    (VF : ∀ i,RelativeScoreTail (fun t=>dot (V t) (F t i)) (fun t=>dot (Q t) (F t i)) K) :
    (0<A ∧ 0<B ∧ ∃ x:R,0<x ∧ ∃ g : Fin (n+2)→R,
      let M : Nat→Fin (n+2)→Fin (h+1)→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (F t))
      ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (x*g i*g j)) ∨
    (∃ g : Fin (n+1)→Fin (n+1)→R,(∀ i j,0≤g i j) ∧
      let M : Nat→Fin (n+1)→Fin (h+1)→R := fun t=>Fin.cases (U t) (F t)
      ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (g i j)) ∨
    (∃ g : Fin (n+1)→Fin (n+1)→R,(∀ i j,0≤g i j) ∧
      let M : Nat→Fin (n+1)→Fin (h+1)→R := fun t=>Fin.cases (V t) (F t)
      ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (g i j)) ∨
    (A=0 ∧ B=0 ∧ (∀ i,f i=(fun _=>0)) ∧ 0<dot a a ∧
      ∃ c:R,0<c ∧ ∀ j,b j= -(c*a j)) := by
  let Z : Fin (n+2)→Fin (h+1)→R := Fin.cases a (Fin.cases b f)
  have ZN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases an (Fin.cases bn fn) i
  let e : Fin (h+1)→R := AwgnFieldProjection.basisVec 0
  have ep : 0<dot e e := by unfold e;rw [basis_dot];change (0:R)<1;grind only
  obtain ⟨x,g,xp,eq⟩ := fixed_line_gram E Ei Z ZN e ep
  let ja : Fin (n+2) := 0
  let jb : Fin (n+2) := (0:Fin (n+1)).succ
  let jf (i : Fin n) : Fin (n+2) := i.succ.succ
  have aeq : a=(fun j=>g ja*x j) := funext (eq ja)
  have beq : b=(fun j=>g jb*x j) := funext (eq jb)
  have na (z : A=0) : g ja≠0 := by
    intro H
    have J : a=(fun _=>0) := by rw [aeq,H];funext j;rw [AwgnFieldToolkit.zero_mul]
    rw [z,J,coordinate_size_zero,AwgnFieldToolkit.zero_add] at mA
    grind only
  have nb (z : B=0) : g jb≠0 := by
    intro H
    have J : b=(fun _=>0) := by rw [beq,H];funext j;rw [AwgnFieldToolkit.zero_mul]
    rw [z,J,coordinate_size_zero,AwgnFieldToolkit.zero_add] at mB
    grind only
  have fll i j : RealConverges (fun t=>F t i j) (g (jf i)*x j) := by
    have H := eq (jf i) j
    change f i j=_ at H
    rw [←H];exact fl i j
  have H := two_macro_shared_line_routes U V P Q F F K w u A B (g ja) (g jb) x (fun i=>g (jf i)) xp
    A0 B0 w0 u0 wl ul na nb (fun j=>by simpa only [aeq] using al j)
    (fun j=>by simpa only [beq] using bl j) fll fll UV UF VF
  rcases H with ⟨⟨ap,bp⟩,L⟩|aR|bR|⟨za,zb,neg,Fz⟩
  · exact Or.inl ⟨ap,bp,dot x x,xp,_,L⟩
  · exact Or.inr (Or.inl (one_macro_on_common_line_clique U F x (g ja/A) (fun i=>g (jf i))
      aR.2.2.1 aR.2.2.2.1 aR.2.2.2.2 fll))
  · exact Or.inr (Or.inr (Or.inl (one_macro_on_common_line_clique V F x (g jb/B) (fun i=>g (jf i))
      bR.2.2.1 bR.2.2.2.1 bR.2.2.2.2 fll)))
  · right;right;right
    have fz i : f i=(fun _=>0) := by
      funext j
      have H := eq (jf i) j
      change f i j=_ at H
      rwa [Fz i,AwgnFieldToolkit.zero_mul] at H
    have ap : 0<dot a a := centroid_heavy_self_positive _
      (by simpa only [za,AwgnFieldToolkit.zero_add] using mA)
    let c := -(g jb/g ja)
    have cp : 0<c := by
      have pp : 0<g ja*g ja := by
        by_cases t : 0<g ja
        · exact AwgnFieldToolkit.mul_pos t t
        · have T := na za
          have m := AwgnFieldToolkit.mul_pos (show 0< -(g ja) by grind only) (show 0< -(g ja) by grind only)
          grind only
      have M := AwgnFieldToolkit.mul_pos (show 0< -(g ja*g jb) by grind only) (inverse_positive_of_positive _ pp)
      have V := AwgnFieldToolkit.div_mul_cancel (a:=1) (na za)
      dsimp [c];grind only
    refine ⟨za,zb,fz,ap,c,cp,fun j=>?_⟩
    rw [aeq,beq]
    have J := AwgnFieldToolkit.div_mul_cancel (a:=g jb) (na za)
    dsimp [c];grind only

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
