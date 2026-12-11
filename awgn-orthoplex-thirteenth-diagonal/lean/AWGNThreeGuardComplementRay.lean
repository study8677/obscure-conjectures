import AWGNFullPolarDisjointActiveSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

set_option maxHeartbeats 6000000 in
theorem three_guard_complement_is_one_ray {d k : Nat}
    (V : Fin 3→Fin d→R) (VI : CoordinateIndependent V)
    (c : Fin 3→R) (c0 : ∀ a,0≤c a)
    (a b e : Fin 3) (ab : a≠b) (ap : 0<c a) (bp : 0<c b) (ez : c e=0)
    (cross : ∀ a b,c a=0→0<c b→dot (V a) (V b)=0)
    (i : Fin k) (p : Fin k→Fin 3→R) (pp : ∀ j u,0≤p j u) (x : Fin k→Fin d→R)
    (xe : ∀ j,x j=(fun l=> -(coordinates V (p j) l)))
    (ort : ∀ u,0<c u→∀ j,i≠j→dot (V u) (x j)=0)
    (ω : Fin k→R) (mass : ∀ j,ω j=0→∃ l,x j l≠0)
    (pair : ∀ j j',j≠j'→ω j=0→dot (x j) (x j')≤0) :
    (∀ j,i≠j→x j=(fun l=> -(p j e*V e l))) ∧
    (∀ j j',i≠j→i≠j'→ω j=0→ω j'=0→j=j') := by
  classical
  have ae : a≠e := by intro h;subst e;rw [ez] at ap;grind only
  have be : b≠e := by intro h;subst e;rw [ez] at bp;grind only
  have cover u : u=a ∨ u=b ∨ u=e := by
    by_cases ha : u=a
    · exact Or.inl ha
    by_cases hb : u=b
    · exact Or.inr (Or.inl hb)
    have valne (i j : Fin 3) (h : i≠j) : i.val≠j.val := fun g=>h (Fin.ext g)
    exact Or.inr (Or.inr (Fin.ext (by
      have h₁ := valne a b ab
      have h₂ := valne a e ae
      have h₃ := valne b e be
      have h₄ := valne u a ha
      have h₅ := valne u b hb
      have ha:=a.isLt;have hb:=b.isLt;have he:=e.isLt;have hu:=u.isLt
      omega)))
  have van j (jn : i≠j) u (up : 0<c u) : p j u=0 := by
    apply orthogonal_polar_vectors_disjoint_supports V VI c (p j) c0 cross _ u up
    intro z zp
    have E := ort z zp j jn
    rw [xe j,show (fun l=> -(coordinates V (p j) l))=(fun l=>(-1:R)*coordinates V (p j) l) by funext l;grind only,
      dot_scale_right_real] at E
    grind only
  have ray j (jn : i≠j) : x j=(fun l=> -(p j e*V e l)) := by
    funext l
    rw [xe j]
    have Y : (fun u=>p j u*V u l)=(fun u=>if u=e then p j e*V e l else 0) := by
      funext u
      rcases cover u with h|h|h
      · subst u;rw [van j jn a ap,AwgnFieldToolkit.zero_mul,ite_eq_right ae]
      · subst u;rw [van j jn b bp,AwgnFieldToolkit.zero_mul,ite_eq_right be]
      · subst u;rw [ite_eq_left rfl]
    change -(finSum (fun u=>p j u*V u l))= -(p j e*V e l)
    rw [Y,AwgnFieldProjection.finSum_single (fun _=>p j e*V e l)]
  refine ⟨ray,?_⟩
  intro j j' h h' w w'
  apply Classical.byContradiction
  intro ne
  have pq k (kn : i≠k) (kw : ω k=0) : 0<p k e := by
    apply Classical.byContradiction
    intro u
    have h₀ := pp k e
    have he : p k e=0 := by grind only
    obtain ⟨l,ln⟩ := mass k kw
    exact ln (by rw [congrFun (ray k kn) l,he,AwgnFieldToolkit.zero_mul];grind only)
  have vpos : 0<dot (V e) (V e) := by
    have p₀ := AwgnFieldProjection.dot_self_nonneg (V e)
    apply Classical.byContradiction
    intro neg
    have pz : dot (V e) (V e)=0 := by grind only
    let ff : Fin 3→R := fun u=>if u=e then 1 else 0
    have zero l : finSum (fun u=>ff u*V u l)=0 := by
      have E : (fun u=>ff u*V u l)=(fun u=>if u=e then V e l else 0) := by
        funext u
        by_cases h : u=e
        · subst u; simp only [ff,ite_true,Lean.Grind.Semiring.one_mul]
        · simp only [ff,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [E,AwgnFieldProjection.finSum_single (fun _=>V e l)]
      exact AwgnFieldProjection.dot_self_eq_zero _ pz l
    have E := VI ff zero e
    simp only [ff,ite_true] at E
    grind only
  have contrary := pair j j' ne w
  rw [ray j h,ray j' h',
    show (fun l=> -(p j e*V e l))=(fun l=>(-(p j e))*V e l) by funext l;grind only,
    show (fun l=> -(p j' e*V e l))=(fun l=>(-(p j' e))*V e l) by funext l;grind only,
    dot_scale_left_real,dot_scale_right_real] at contrary
  have J := mul_pos (pq j h w) (mul_pos (pq j' h' w') vpos)
  grind only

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
