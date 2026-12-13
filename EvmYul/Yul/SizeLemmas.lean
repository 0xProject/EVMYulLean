import EvmYul.Yul.Ast

namespace EvmYul

namespace Yul

namespace SizeLemmas

section

open EvmYul Ast Expr Stmt FunctionDefinition

variable {expr arg : Expr}
         {stmt : Stmt}
         {exprs args args' : List Expr}
         {stmts : List Stmt}
         {f : FunctionDefinition}
         {fName : YulFunctionName}
         {prim : PrimOp}
         {α : Type}
         {xs ys : List α}

-- ============================================================================
--  SIZEOF LEMMAS
-- ============================================================================

@[simp]
lemma Zero.zero_le {n : ℕ} : Zero.zero ≤ n := Nat.zero_le _

@[simp]
lemma List.zero_lt_sizeOf : 0 < sizeOf xs
:= by
  rcases xs <;> simp +arith

@[simp]
lemma List.reverseAux_size : sizeOf (List.reverseAux args args') = sizeOf args + sizeOf args' - 1 := by
  induction args generalizing args' with
    | nil => simp [List.reverseAux]
    | cons z zs ih =>
      simp only [List.reverseAux, ih, List.cons.sizeOf_spec]
      omega

@[simp]
lemma List.reverse_size : sizeOf (args.reverse) = sizeOf args := by
  unfold List.reverse
  rw [List.reverseAux_size]
  simp +arith

/--
  Expressions have positive size.
-/
@[simp]
lemma Expr.zero_lt_sizeOf : 0 < sizeOf expr := by
  rcases expr <;> simp +arith

@[simp]
lemma Stmt.sizeOf_stmt_ne_0 : sizeOf stmt ≠ 0 := by
  cases stmt <;> simp +arith

/--
  Statements have positive size.
-/
@[simp]
lemma Stmt.zero_lt_sizeOf : 0 < sizeOf stmt := by
  have : sizeOf stmt ≠ 0 := Stmt.sizeOf_stmt_ne_0
  omega

/--
  Lists of expressions have positive size.
-/
@[simp]
lemma Expr.zero_lt_sizeOf_List : 0 < sizeOf exprs := by
  cases exprs <;> simp +arith

@[simp]
lemma Expr.sizeOf_head_lt_sizeOf_List : sizeOf expr < sizeOf (expr :: exprs) := by
  simp +arith

@[simp]
lemma Expr.sizeOf_tail_lt_sizeOf_List : sizeOf exprs < sizeOf (expr :: exprs) := by
  simp +arith

/--
  Lists of statements have positive size.
-/
@[simp]
lemma Stmt.zero_lt_sizeOf_List : 0 < sizeOf stmts := by
  cases stmts <;> simp +arith

/--
  Function definitions have positive size.
-/
@[simp]
lemma FunctionDefinition.zero_lt_sizeOf : 0 < sizeOf f := by
  cases f; simp +arith

@[simp]
lemma Expr.sizeOf_args_lt_sizeOf_Call : sizeOf args < sizeOf (Call (Sum.inr fName) args) := by
  simp +arith

@[simp]
lemma Expr.sizeOf_args_lt_sizeOf_PrimCall : sizeOf args < sizeOf (Call (Sum.inl prim) args) := by
  simp +arith

/--
  The size of the body of a function is less than the size of the function itself.
-/
@[simp]
lemma FunctionDefinition.sizeOf_body_lt_sizeOf : sizeOf (body f) < sizeOf f := by
  cases f; simp +arith [body]

lemma FunctionDefinition.sizeOf_body_succ_lt_sizeOf : sizeOf (FunctionDefinition.body f) + 1 < sizeOf f := by
  cases f
  simp only [body, FunctionDefinition.Def.sizeOf_spec]
  have h := @List.zero_lt_sizeOf Identifier ‹_›
  omega

/--
  The size of the head of a list of statements is less than the size of a block containing the whole list.
-/
@[simp]
lemma Stmt.sizeOf_head_lt_sizeOf : sizeOf stmt < sizeOf (Block (stmt :: stmts)) := by
  simp only [Block.sizeOf_spec, List.cons.sizeOf_spec]
  omega

/--
  The size of the head of a list of statements is less than the size of a block containing the whole list.
-/
@[simp]
lemma Stmt.sizeOf_head_lt_sizeOf_tail : sizeOf (Block stmts) < sizeOf (Block (stmt :: stmts)) := by
  simp +arith

end

end SizeLemmas

end Yul

end EvmYul
