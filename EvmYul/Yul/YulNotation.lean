import EvmYul.Yul.Ast
import Lean.Parser
import Lean.Elab.Term
import EvmYul.Operations

namespace EvmYul

namespace Yul

namespace Notation

open Ast Lean Parser Elab Term

def yulKeywords := ["let", "if", "default", "switch", "case"]

def idFirstChar : Array Char := Id.run <| do
  let mut arr := #[]
  for i in [0:26] do
    arr := arr.push (Char.ofNat ('a'.toNat + i))
  for i in [0:26] do
    arr := arr.push (Char.ofNat ('A'.toNat + i))
  arr := (arr.push '_').push '$'
  return arr

def idSubsequentChar : Array Char := Id.run <| do
  let mut arr := idFirstChar
  for i in [0:10] do
    arr := arr.push (Char.ofNat ('0'.toNat + i))
  return arr.push '.'

def idFn : ParserFn := fun c s => Id.run do
  let start := s.pos
  if h : c.atEnd start then
    s.mkEOIError
  else
    let fst := c.get' start h
    if not (idFirstChar.contains fst) then
      return s.mkError "yul identifier"
    let s := takeWhileFn idSubsequentChar.contains c (s.next c start)
    let stop := s.pos
    let str := c.extract start stop
    let name := .str .anonymous str
    if yulKeywords.contains str then
      return s.mkError "yul identifier"
    mkIdResult start none name true c s

def idNoAntiquot : Parser := { fn := idFn }

section
open PrettyPrinter Parenthesizer Syntax.MonadTraverser Formatter

@[combinator_formatter idNoAntiquot]
def idNoAntiquot.formatter : Formatter := do
  Formatter.checkKind identKind
  let Syntax.ident info _ idn _ ← getCur
    | throwError m!"not an ident: {← getCur}"
  Formatter.pushToken info idn.toString true
  goLeft

@[combinator_parenthesizer idNoAntiquot]
def idNoAntiquot.parenthesizer := Parenthesizer.visitToken
end

@[run_parser_attribute_hooks]
def ident : Parser := withAntiquot (mkAntiquot "ident" identKind) idNoAntiquot

declare_syntax_cat expr
declare_syntax_cat stmt

syntax identifier_list := ident,*
syntax typed_identifier_list := ident,*
syntax function_call := ident "(" expr,* ")"
syntax yul_block := "{" stmt* "}"
syntax if' := "if" expr yul_block
syntax function_definition :=
  "function" ident "(" typed_identifier_list ")"
    ("->" typed_identifier_list)?
    yul_block
syntax params_list := "[" typed_identifier_list "]"
syntax variable_declaration := "let" ident (":=" expr)?
-- syntax let_str_literal := "let" ident ":=" str -- TODO(fix)
syntax variable_declarations := "let" typed_identifier_list (":=" expr)?
syntax for_loop := "for" yul_block expr yul_block yul_block
syntax assignment := identifier_list ":=" expr

syntax stmtlist := stmt*

syntax yul_block : stmt
syntax if' : stmt
syntax function_definition : stmt
syntax variable_declarations : stmt
syntax assignment : stmt
syntax expr : stmt
-- syntax let_str_literal : stmt -- TODO(fix)
syntax for_loop : stmt
syntax "break" : stmt
syntax "continue" : stmt
syntax "leave" : stmt

syntax ident : expr
syntax numLit : expr
syntax function_call: expr

syntax yul_default := "default" yul_block
syntax yul_case := "case" expr yul_block
syntax yul_switch := "switch" expr yul_case+ (yul_default)?
syntax yul_switch_default := "switch" expr yul_default

syntax yul_switch : stmt
syntax yul_switch_default : stmt

scoped syntax:max "<<" expr ">>" : term
scoped syntax:max "<f" function_definition ">" : term
scoped syntax:max "<s" stmt ">" : term
scoped syntax:max "<ss" stmt ">" : term
scoped syntax:max "<params" params_list ">" : term

def translateString (s : String) : TermElabM Term := 
  pure (Syntax.mkStrLit s)

partial def translatePrimOp (primOp : PrimOp) : TermElabM Term := do
  let (family, instr) ← familyAndInstr primOp
  PrettyPrinter.delab (
    ←Lean.Meta.mkAppM
      family.toName
      #[←Lean.Meta.mkAppOptM instr.toName #[mkConst YulTag]]
  )
  where
    familyAndInstr (primOp : PrimOp) : TermElabM (String × String) := do
      let family :: instr :: [] := toString primOp |>.splitOn | throwError s!"{primOp} shape not <family> <instruction>"
      pure (family, (instr.drop 1).dropEnd 1 |>.toString)
    YulTag : Name := "EvmYul.OperationType.Yul".toName

private def lastComponentAsString : Name → String
  | .str _ s => s
  | _ => ""

partial def translateIdent (idn : TSyntax `ident) : TSyntax `term :=
  Syntax.mkStrLit (lastComponentAsString idn.getId)

def parseFunction : String → PrimOp ⊕ Identifier
  | "stop" => .inl .STOP
  | "add" => .inl .ADD
  | "sub" => .inl .SUB
  | "mul" => .inl .MUL
  | "div" => .inl .DIV
  | "sdiv" => .inl .SDIV
  | "mod" => .inl .MOD
  | "smod" => .inl .SMOD
  | "addmod" => .inl .ADDMOD
  | "mulmod" => .inl .MULMOD
  | "exp" => .inl .EXP
  | "signextend" => .inl .SIGNEXTEND
  | "lt" => .inl .LT
  | "gt" => .inl .GT
  | "slt" => .inl .SLT
  | "sgt" => .inl .SGT
  | "eq" => .inl .EQ
  | "iszero" => .inl .ISZERO
  | "and" => .inl .AND
  | "or" => .inl .OR
  | "xor" => .inl .XOR
  | "not" => .inl .NOT
  | "byte" => .inl .BYTE
  | "shl" => .inl .SHL
  | "shr" => .inl .SHR
  | "sar" => .inl .SAR
  | "clz" => .inl .CLZ
  | "keccak256" => .inl .KECCAK256
  | "address" => .inl .ADDRESS
  | "balance" => .inl .BALANCE
  | "origin" => .inl .ORIGIN
  | "caller" => .inl .CALLER
  | "callvalue" => .inl .CALLVALUE
  | "calldataload" => .inl .CALLDATALOAD
  | "calldatacopy" => .inl .CALLDATACOPY
  | "calldatasize" => .inl .CALLDATASIZE
  | "codesize" => .inl .CODESIZE
  | "codecopy" => .inl .CODECOPY
  | "gasprice" => .inl .GASPRICE
  | "extcodesize" => .inl .EXTCODESIZE
  | "extcodecopy" => .inl .EXTCODECOPY
  | "returndatasize" => .inl .RETURNDATASIZE
  | "returndatacopy" => .inl .RETURNDATACOPY
  | "extcodehash" => .inl .EXTCODEHASH
  | "blockhash" => .inl .BLOCKHASH
  | "coinbase" => .inl .COINBASE
  | "timestamp" => .inl .TIMESTAMP
  | "number" => .inl .NUMBER
  | "prevrandao" => .inl .PREVRANDAO
  | "gaslimit" => .inl .GASLIMIT
  | "chainid" => .inl .CHAINID
  | "selfbalance" => .inl .SELFBALANCE
  | "basefee" => .inl .BASEFEE
  | "blobhash" => .inl .BLOBHASH
  | "blobbasefee" => .inl .BLOBBASEFEE
  | "mload" => .inl .MLOAD
  | "mstore" => .inl .MSTORE
  | "mstore8" => .inl .MSTORE8
  | "sload" => .inl .SLOAD
  | "sstore" => .inl .SSTORE
  | "tload" => .inl .TLOAD
  | "tstore" => .inl .TSTORE
  | "mcopy" => .inl .MCOPY
  | "msize" => .inl .MSIZE
  | "gas" => .inl .GAS
  | "pop" => .inl .POP
  | "revert" => .inl .REVERT
  | "return" => .inl .RETURN
  | "invalid" => .inl .INVALID
  | "selfdestruct" => .inl .SELFDESTRUCT
  | "create" => .inl .CREATE
  | "create2" => .inl .CREATE2
  | "call" => .inl .CALL
  | "staticcall" => .inl .STATICCALL
  | "delegatecall" => .inl .DELEGATECALL
  | "callcode" => .inl .CALLCODE
  -- | "loadimmutable" => .inl  .LOADI
  | "log0" => .inl .LOG0
  | "log1" => .inl .LOG1
  | "log2" => .inl .LOG2
  | "log3" => .inl .LOG3
  | "log4" => .inl .LOG4
  | userF => .inr userF

partial def translateExpr (expr : TSyntax `expr) : TermElabM Term :=
  match expr with
    | `(expr| $idn:ident) =>
      match lastComponentAsString (TSyntax.getId idn) with
      | "true" => `(Expr.Lit (.ofNat 1))
      | "false" => `(Expr.Lit (.ofNat 0))
      | _ => `(Expr.Var $(translateIdent idn))
    | `(expr| $num:num) => `(Expr.Lit (.ofNat $num))
    | `(expr| $name:ident($args:expr,*)) => do
      let args' ← (args : TSyntaxArray `expr).mapM translateExpr
      let f' := parseFunction (lastComponentAsString (TSyntax.getId name))
      match f' with
        | .inl primOp =>
          let primOp ← translatePrimOp primOp
          `(Expr.Call (Sum.inl $primOp) [$args',*])
        | .inr yulFunctionName =>
          let yulFunctionName ← translateString yulFunctionName
          `(Expr.Call (Sum.inr $yulFunctionName) [$args',*])
    | _ => throwError "unknown expr"

partial def translateExpr' (expr : TSyntax `expr) : TermElabM Term :=
  match expr with
  | `(expr| $num:num) => `(.ofNat $num)
  | `(expr| $idn:ident) =>
    match lastComponentAsString (TSyntax.getId idn) with
    | "true" => `(.ofNat 1)
    | "false" => `(.ofNat 0)
    | _ => translateExpr expr
  | exp => translateExpr exp

partial def translateParamsList
  (params : TSyntax `EvmYul.Yul.Notation.params_list)
: TermElabM Term :=
  match params with
  | `(params_list| [ $args:ident,* ]) => do
    let args' := (args : TSyntaxArray _).map translateIdent
    `([$args',*])
  | _ => throwError (toString params.raw)

mutual
partial def translateFdef
  (fdef : TSyntax `EvmYul.Yul.Notation.function_definition)
: TermElabM Term :=
  match fdef with
  | `(function_definition| function $_:ident($args:ident,*) $body:yul_block) => do
    let args' := (args : TSyntaxArray _).map translateIdent
    let body' ← translateBlock body
    `(EvmYul.Yul.Ast.FunctionDefinition.Def [$args',*] [] [$body',*])
  | `(function_definition| function $_:ident($args:ident,*) -> $rets,* $body:yul_block) => do
    let args' := (args : TSyntaxArray _).map translateIdent
    let rets' := (rets : TSyntaxArray _).map translateIdent
    let body' ← translateBlock body
    `(EvmYul.Yul.Ast.FunctionDefinition.Def [$args',*] [$rets',*] [$body',*])
  | _ => throwError (toString fdef.raw)

partial def translateStmt (stmt : TSyntax `stmt) : TermElabM Term :=
  match stmt with

  -- Block
  | `(stmt| $body:yul_block) => do
    let stmts' ← translateBlock body
    `(Stmt.Block ([$stmts',*]))

  -- If
  | `(stmt| if $cond:expr $body:yul_block) => do
    let cond' ← translateExpr cond
    let body' ← translateBlock body
    `(Stmt.If $cond' [$body',*])

  -- Switch
  | `(stmt| switch $expr:expr $cases:yul_case* $[$dflt:yul_default]?) => do
    let expr ← translateExpr expr
    let switchCases ← cases.mapM translateCase
    let dflt ← match dflt with
                 | .none => `([])
                 | .some dflt => `([$(← translateDefault dflt),*])
    `(Stmt.Switch $expr [$switchCases,*] $dflt)

  -- Switch
  | `(stmt| switch $expr:expr $dflt:yul_default) => do
    let expr ← translateExpr expr
    let dflt ← translateDefault dflt
    `(Stmt.Switch $expr [] ([$dflt,*]))

  -- Let
  | `(stmt| let $ids:ident,* := $expr:expr) => do
    let ids' := (ids : TSyntaxArray _).map translateIdent
    let expr ← translateExpr expr
    `(Stmt.Let [$ids',*] (.some $expr))

  -- LetEq
  -- | `(stmt| let $idn:ident := $init:expr) => do
  --   let idn' := translateIdent idn
  --   let expr' ← translateExpr init
  --   `(Stmt.Let [$idn'] (.some $expr'))

  -- TODO(fix)
  -- | `(stmt| let $idn:ident := $s:str) => do
  --   let idn' := translateIdent idn
  --   `(Stmt.LetEq $idn' _)

  -- Let
  | `(stmt| let $ids:ident,*) => do
    let ids' := (ids : TSyntaxArray _).map translateIdent
    `(Stmt.Let [$ids',*] .none)

  -- Assign
  | `(stmt| $ids:ident,* := $expr:expr) => do
    let ids' := (ids : TSyntaxArray _).map translateIdent
    let expr ← translateExpr expr
    `(Stmt.Assign [$ids',*] $expr)

  -- ExprStmt
  | `(stmt| $expr:expr) => do
    let expr ← translateExpr expr
    `(Stmt.ExprStmtCall $expr)

  -- For
  | `(stmt| for $pre:yul_block $cond:expr $post:yul_block $body:yul_block) => do
    let pre' ← translateBlock pre
    let cond' ← translateExpr cond
    let post' ← translateBlock post
    let body' ← translateBlock body
    `(Stmt.For [$pre',*] $cond' [$post',*] [$body',*])

  -- Break
  | `(stmt| break) => `(Stmt.Break)

  -- Continue
  | `(stmt| continue) => `(Stmt.Continue)

  -- Leave
  | `(stmt| leave) => `(Stmt.Leave)

  -- Anything else
  | _ => throwError (toString stmt.raw)

partial def translateBlock
  (block : TSyntax `EvmYul.Yul.Notation.yul_block)
: TermElabM (Array Term) :=
  match block with
  | `(yul_block| { $stmts:stmt* }) => stmts.mapM translateStmt
  | _ => throwError (toString block.raw)

partial def translateCase
  (caseStx : TSyntax `EvmYul.Yul.Notation.yul_case)
: TermElabM Term :=
  match caseStx with
  | `(yul_case| case $lit:expr $body:yul_block) => do
    let lit' ← translateExpr' lit
    let body' ← translateBlock body
    `(($lit', [$body',*]))
  | _ => throwError (toString caseStx.raw)

partial def translateDefault
  (defaultStx : TSyntax `EvmYul.Yul.Notation.yul_default)
: TermElabM (Array Term) :=
  match defaultStx with
  | `(yul_default| default $body:yul_block) => translateBlock body
  | _ => throwError (toString defaultStx.raw)
end

partial def translateStmtList (stmt : TSyntax `stmt) : TermElabM Term :=
  match stmt with
  | `(stmt| $body:yul_block) => do
    let stmts' ← translateBlock body
    `([$stmts',*])
  | _ => throwError (toString stmt.raw)

private def elabWith {β : SyntaxNodeKinds}
  (x : Syntax) (translator : TSyntax β → TermElabM Term) : TermElabM Lean.Expr := do
  elabTerm (←translator (TSyntax.mk (ks := β) x)) .none

elab "<<" e:expr ">>"               : term => elabWith e translateExpr
elab "<f" f:function_definition ">" : term => elabWith f translateFdef
elab "<s" s:stmt ">"                : term => elabWith s translateStmt
elab "<ss" ss:stmt ">"              : term => elabWith ss translateStmtList
elab "<params" p:params_list ">"    : term => elabWith p translateParamsList

def f : FunctionDefinition := <f
  function sort2(a, b) -> x, y {
    if lt(a, b) {
      x := a
      y := b
      leave
    }
    x := b
    y := a
  }
>

example : <<f(42)>> = (.Call (Sum.inr "f") [Expr.Lit ⟨42⟩]) := rfl
example : <params [a,b,c] > = ["a", "b", "c"] := rfl
example : << bar >> = Expr.Var "bar" := rfl
example : << 42 >> = Expr.Lit ⟨42⟩ := rfl
example : <s break > = Stmt.Break := rfl
example : <s let a, b := f(42) > = Stmt.Let ["a", "b"] (.some (.Call (Sum.inr "f") [Expr.Lit ⟨42⟩])) := rfl
example : <s let a > = Stmt.Let ["a"] .none := rfl
example : <s let a := 5 > = Stmt.Let ["a"] (.some (.Lit ⟨5⟩)) := rfl
example : <s a, b := f(42) > = Stmt.Assign ["a", "b"] (.Call (Sum.inr "f") [Expr.Lit ⟨42⟩]) := rfl
example : <s a := 42 > = Stmt.Assign ["a"] (.Lit ⟨42⟩) := rfl

example : <s c := add(a, b) > = Stmt.Assign ["c"] (Expr.Call (Sum.inl (Operation.StopArith Operation.SAOp.ADD)) [Expr.Var "a", Expr.Var "b"]) := rfl
example : <s let c := sub(a, b) > = Stmt.Let ["c"] (.some (Expr.Call (Sum.inl (Operation.StopArith Operation.SAOp.SUB)) [Expr.Var "a", Expr.Var "b"])) := rfl
example : <s let a := 5 > = Stmt.Let ["a"] (.some (.Lit ⟨5⟩)) := rfl
example : <s {} >
  = Stmt.Block [] := rfl
example : <s
{
  break
  let a := 5
  break
}
> = Stmt.Block [<s break>, <s let a := 5>, <s break>] := rfl
example : <s
  if a {
    let b := 5
    break
  }
> = Stmt.If <<a>> [<s let b := 5>, <s break >] := rfl

example : <ss {
  let a
  let b
  let c
} > = [<s let a>, <s let b>, <s let c>] := rfl

example : <s for {} 0 {} {} > = Stmt.For [] (.Lit ⟨0⟩) [] [] := by rfl

example : <<
  add(1, 1)
  >> = Expr.Call (Sum.inl (Operation.StopArith Operation.SAOp.ADD)) [Expr.Lit ⟨1⟩, Expr.Lit ⟨1⟩] := rfl

example : <s
  for {} lt(i, exponent) { i := add(i, 1) }
  {
    result := mul(result, base)
  }
> = Stmt.For [] <<lt(i, exponent)>> [<s i := add(i, 1)>]
      [<s result := mul(result, base)>] := rfl

example : <s
  for { let i := 0 } lt(i, exponent) { i := add(i, 1) }
  {
    result := mul(result, base)
  }
> = Stmt.For [<s let i := 0>] <<lt(i, exponent)>> [<s i := add(i, 1)>]
      [<s result := mul(result, base)>] := rfl

def sort2 : FunctionDefinition := <f
  function sort2(a, b) -> x, y {
    if lt(a, b) {
      x := a
      y := b
      leave
    }
    x := b
    y := a
  }
>

def no_rets : FunctionDefinition := <f
  function no_rets(a, b) {
  }
>

example : <s
  switch a
  case 42 { continue }
  default { break }
> = Stmt.Switch (Expr.Var "a") [(⟨42⟩, [.Continue])] [.Break] := rfl

example : <s let a, b, c > = Stmt.Let ["a", "b", "c"] .none := rfl
example : <s revert(0, 0) > = Stmt.ExprStmtCall (.Call (Sum.inl (.System (.REVERT))) [(Expr.Lit ⟨0⟩), (Expr.Lit ⟨0⟩)]) := rfl
example : <s if 1 { leave } > = Stmt.If (.Lit ⟨1⟩) [Stmt.Leave] := rfl
example : <s {
    if 1 { leave }
    leave
  }
> = Stmt.Block [Stmt.If (.Lit ⟨1⟩) [.Leave], .Leave] := rfl
example : << true >> = Expr.Lit (.ofNat 1) := rfl
example : << false >> = Expr.Lit (.ofNat 0) := rfl
example : << clz(x) >> = Expr.Call (Sum.inl (.CompBit .CLZ)) [Expr.Var "x"] := rfl
example : <s stop() > = Stmt.ExprStmtCall (.Call (Sum.inl .STOP) []) := rfl
example : <s invalid() > = Stmt.ExprStmtCall (.Call (Sum.inl .INVALID) []) := rfl
example : << basefee() >> = Expr.Call (Sum.inl .BASEFEE) [] := rfl
example : << prevrandao() >> = Expr.Call (Sum.inl .PREVRANDAO) [] := rfl
example : << blobhash(0) >> = Expr.Call (Sum.inl .BLOBHASH) [Expr.Lit ⟨0⟩] := rfl
example : << blobbasefee() >> = Expr.Call (Sum.inl .BLOBBASEFEE) [] := rfl
example : <s mstore8(0, 1) > = Stmt.ExprStmtCall (.Call (Sum.inl .MSTORE8) [Expr.Lit ⟨0⟩, Expr.Lit ⟨1⟩]) := rfl
example : << tload(0) >> = Expr.Call (Sum.inl .TLOAD) [Expr.Lit ⟨0⟩] := rfl
example : <s tstore(0, 1) > = Stmt.ExprStmtCall (.Call (Sum.inl .TSTORE) [Expr.Lit ⟨0⟩, Expr.Lit ⟨1⟩]) := rfl
example : <s mcopy(0, 32, 32) > = Stmt.ExprStmtCall (.Call (Sum.inl .MCOPY) [Expr.Lit ⟨0⟩, Expr.Lit ⟨32⟩, Expr.Lit ⟨32⟩]) := rfl
example : <s log0(0, 32) > = Stmt.ExprStmtCall (.Call (Sum.inl .LOG0) [Expr.Lit ⟨0⟩, Expr.Lit ⟨32⟩]) := rfl
example : <s selfdestruct(0) > = Stmt.ExprStmtCall (.Call (Sum.inl .SELFDESTRUCT) [Expr.Lit ⟨0⟩]) := rfl
example : << create(0, 0, 0) >> = Expr.Call (Sum.inl .CREATE) [Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩] := rfl
example : << create2(0, 0, 0, 0) >> = Expr.Call (Sum.inl .CREATE2) [Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩] := rfl
example : << codesize() >> = Expr.Call (Sum.inl .CODESIZE) [] := rfl
example : <s codecopy(0, 0, 0) > = Stmt.ExprStmtCall (.Call (Sum.inl .CODECOPY) [Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩]) := rfl
example : <s extcodecopy(0, 0, 0, 0) > = Stmt.ExprStmtCall (.Call (Sum.inl .EXTCODECOPY) [Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩, Expr.Lit ⟨0⟩]) := rfl
example : << extcodehash(0) >> = Expr.Call (Sum.inl .EXTCODEHASH) [Expr.Lit ⟨0⟩] := rfl
example : <s
  switch a
  case true { leave }
  case false { continue }
> = Stmt.Switch (Expr.Var "a") [(.ofNat 1, [.Leave]), (.ofNat 0, [.Continue])] [] := rfl

end Notation

end Yul

end EvmYul
