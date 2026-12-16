import EvmYul.Yul.Interpreter
import EvmYul.Yul.ScopingEquiv
import EvmYul.Yul.WellScoped
import EvmYul.Yul.YulNotation

namespace EvmYul

namespace Yul

open Ast SizeLemmas

def callerAddressUInt256 : UInt256 := ⟨101⟩
def storageAddressUInt256 : UInt256 := ⟨102⟩
def caller2AddressUInt256 : UInt256 := ⟨103⟩
def storage2AddressUInt256 : UInt256 := ⟨104⟩
def callerAddress := AccountAddress.ofUInt256 callerAddressUInt256
def storageAddress := AccountAddress.ofUInt256 storageAddressUInt256
def caller2Address := AccountAddress.ofUInt256 caller2AddressUInt256
def storage2Address := AccountAddress.ofUInt256 storage2AddressUInt256


def stateEg₁ : Yul.State :=
  let storageCode : YulContract := 
  
  
{
dispatcher := 
      <s {
                mstore(64, 0x80)
                if iszero(lt(calldatasize(), 4))
                {
                    switch shr(224, calldataload(0))
                    case 0x2e64cec1 { external_fun_retrieve() }
                    case 0x6057361d { external_fun_store() }
                    case 0xd54d0506 {
                        external_fun_storageCallCodeTest()
                    }
                    case 0xdd15ce8e {
                        external_fun_storageDelegateCallTest()
                    }
                }
                revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            } >,
functions := (∅ : Std.TreeMap YulFunctionName Yul.Ast.FunctionDefinition compare)

            |>.insert
          "revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb"
          <f
          function revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
            { revert(0, 0) }
            
           >

          |>.insert
          "revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b"
          <f
          function revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
            { revert(0, 0) }
            
           >

          |>.insert
          "abi_decode"
          <f
          function abi_decode(headStart, dataEnd)
            {
                if slt(sub(dataEnd, headStart), 0)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
            }
            
           >

          |>.insert
          "abi_encode_uint256_to_uint256"
          <f
          function abi_encode_uint256_to_uint256(value, pos)
            { mstore(pos, value) }
            
           >

          |>.insert
          "abi_encode_uint256"
          <f
          function abi_encode_uint256(headStart, value0) -> tail
            {
                tail := add(headStart, 32)
                abi_encode_uint256_to_uint256(value0, headStart)
            }
            
           >

          |>.insert
          "external_fun_retrieve"
          <f
          function external_fun_retrieve()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                abi_decode(4, calldatasize())
                let ret := fun_retrieve()
                let memPos := mload(64)
                let _1 := abi_encode_uint256(memPos, ret)
                return(memPos, sub(_1, memPos))
            }
            
           >

          |>.insert
          "validator_revert_uint256"
          <f
          function validator_revert_uint256(value)
            { if 0 { revert(0, 0) } }
            
           >

          |>.insert
          "abi_decode_uint256"
          <f
          function abi_decode_uint256(offset, end) -> value
            {
                value := calldataload(offset)
                validator_revert_uint256(value)
            }
            
           >

          |>.insert
          "abi_decode_tuple_uint256"
          <f
          function abi_decode_tuple_uint256(headStart, dataEnd) -> value0
            {
                if slt(sub(dataEnd, headStart), 32)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
                value0 := abi_decode_uint256(headStart, dataEnd)
            }
            
           >

          |>.insert
          "external_fun_store"
          <f
          function external_fun_store()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                let _1 := abi_decode_tuple_uint256(4, calldatasize())
                fun_store(_1)
                return(0, 0)
            }
            
           >

          |>.insert
          "external_fun_storageCallCodeTest"
          <f
          function external_fun_storageCallCodeTest()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                abi_decode(4, calldatasize())
                fun_storageCallCodeTest()
                return(0, 0)
            }
            
           >

          |>.insert
          "external_fun_storageDelegateCallTest"
          <f
          function external_fun_storageDelegateCallTest()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                abi_decode(4, calldatasize())
                fun_storageDelegateCallTest()
                return(0, 0)
            }
            
           >

          |>.insert
          "revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74"
          <f
          function revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            { revert(0, 0) }
            
           >

          |>.insert
          "fun_retrieve"
          <f
          function fun_retrieve() -> var
            {
                var :=  sload( 0x00)
            }
            
           >

          |>.insert
          "update_byte_slice_shift"
          <f
          function update_byte_slice_shift(value, toInsert) -> result
            {
                toInsert := toInsert
                result := toInsert
            }
            
           >

          |>.insert
          "update_storage_value_offset_uint256_to_uint256"
          <f
          function update_storage_value_offset_uint256_to_uint256(slot, value)
            {
                let _1 := sload(slot)
                let _2 := update_byte_slice_shift(_1, value)
                sstore(slot, _2)
            }
            
           >

          |>.insert
          "fun_store"
          <f
          function fun_store(var_num)
            {
                update_storage_value_offset_uint256_to_uint256(0x00, var_num)
            }
            
           >

          |>.insert
          "panic_error_0x41"
          <f
          function panic_error_0x41()
            {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(0, 0x24)
            }
            
           >

          |>.insert
          "finalize_allocation"
          <f
          function finalize_allocation(memPtr, size)
            {
                let newFreePtr := add(memPtr, and(add(size, 31), not(31)))
                if or(gt(newFreePtr, 0xffffffffffffffff), lt(newFreePtr, memPtr)) { panic_error_0x41() }
                mstore(64, newFreePtr)
            }
            
           >

          |>.insert
          "allocate_memory"
          <f
          function allocate_memory(size) -> memPtr
            {
                memPtr := mload(64)
                finalize_allocation(memPtr, size)
            }
            
           >

          |>.insert
          "array_allocation_size_bytes"
          <f
          function array_allocation_size_bytes(length) -> size
            {
                if gt(length, 0xffffffffffffffff) { panic_error_0x41() }
                size := and(add(length, 31), not(31))
                size := add(size, 0x20)
            }
            
           >

          |>.insert
          "allocate_memory_array_bytes"
          <f
          function allocate_memory_array_bytes(length) -> memPtr
            {
                let _1 := array_allocation_size_bytes(length)
                memPtr := allocate_memory(_1)
                mstore(memPtr, length)
            }
            
           >

          |>.insert
          "extract_returndata"
          <f
          function extract_returndata() -> data
            {
                let _1 := returndatasize()
                switch _1
                case 0 { data := 96 }
                default {
                    let _2 := returndatasize()
                    data := allocate_memory_array_bytes(_2)
                    let _3 := returndatasize()
                    returndatacopy(add(data, 0x20), 0, _3)
                }
            }
            
           >

          |>.insert
          "fun_storageCallCodeTest"
          <f
          function fun_storageCallCodeTest()
            {
                let expr_mpos :=  mload(64)
                let _1 := add(expr_mpos, 0x20)
                mstore(_1, shl(224, 0x2a24ab1f))
                _1 := add(expr_mpos, 36)
                mstore(expr_mpos, add(sub(_1, expr_mpos),  not(31)))
                finalize_allocation(expr_mpos, sub(_1, expr_mpos))
                let _2 := mload(expr_mpos)
                let _3 := gas()
                pop(callcode(_3,  104, 0, add(expr_mpos,  0x20),  _2, 0, 0))
                pop(extract_returndata())
            }
            
           >

          |>.insert
          "fun_storageDelegateCallTest"
          <f
          function fun_storageDelegateCallTest()
            {
                let expr_55_mpos :=  mload(64)
                let _1 := add(expr_55_mpos, 0x20)
                mstore(_1,  shl(224, 0x2a24ab1f))
                _1 := add(expr_55_mpos, 36)
                mstore(expr_55_mpos, add(sub(_1, expr_55_mpos),  not(31)))
                finalize_allocation(expr_55_mpos, sub(_1, expr_55_mpos))
                let _2 := mload(expr_55_mpos)
                let _3 := gas()
                pop(delegatecall(_3,  104,  add(expr_55_mpos,  0x20),  _2, 0, 0))
                pop(extract_returndata())
            }
        
           >


}  
  
  let storageAccount : Account .Yul :=
    { code := storageCode
    , balance := ⟨1000⟩
    , nonce := ⟨0⟩ 
    , storage := Std.TreeMap.ofList [(⟨0⟩, ⟨21⟩)] compare
    , tstorage := ∅
    }
  let callerCode : YulContract := 
  
  {
dispatcher := 
      <s {
                mstore(64, 0x80)
                if iszero(lt(calldatasize(), 4))
                {
                    if eq(0x5ec1cee6, shr(224, calldataload(0)))
                    {
                        external_fun_testStoreAndRetrieveExternal()
                    }
                }
                revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            } >,
functions := (∅ : Std.TreeMap YulFunctionName Yul.Ast.FunctionDefinition compare)

            |>.insert
          "revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb"
          <f
          function revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
            { revert(0, 0) }
            
           >

          |>.insert
          "revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b"
          <f
          function revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
            { revert(0, 0) }
            
           >

          |>.insert
          "validator_revert_uint256"
          <f
          function validator_revert_uint256(value)
            { if 0 { revert(0, 0) } }
            
           >

          |>.insert
          "abi_decode_uint256"
          <f
          function abi_decode_uint256(offset, end) -> value
            {
                value := calldataload(offset)
                validator_revert_uint256(value)
            }
            
           >

          |>.insert
          "abi_decode_tuple_uint256"
          <f
          function abi_decode_tuple_uint256(headStart, dataEnd) -> value0
            {
                if slt(sub(dataEnd, headStart), 32)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
                value0 := abi_decode_uint256(headStart, dataEnd)
            }
            
           >

          |>.insert
          "external_fun_testStoreAndRetrieveExternal"
          <f
          function external_fun_testStoreAndRetrieveExternal()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                let _1 := abi_decode_tuple_uint256(4, calldatasize())
                fun_testStoreAndRetrieveExternal(_1)
                return(0, 0)
            }
            
           >

          |>.insert
          "revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74"
          <f
          function revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            { revert(0, 0) }
            
           >

          |>.insert
          "revert_error_0cc013b6b3b6beabea4e3a74a6d380f0df81852ca99887912475e1f66b2a2c20"
          <f
          function revert_error_0cc013b6b3b6beabea4e3a74a6d380f0df81852ca99887912475e1f66b2a2c20()
            { revert(0, 0) }
            
           >

          |>.insert
          "panic_error_0x41"
          <f
          function panic_error_0x41()
            {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(0, 0x24)
            }
            
           >

          |>.insert
          "finalize_allocation"
          <f
          function finalize_allocation(memPtr, size)
            {
                let newFreePtr := add(memPtr, and(add(size, 31), not(31)))
                if or(gt(newFreePtr, 0xffffffffffffffff), lt(newFreePtr, memPtr)) { panic_error_0x41() }
                mstore(64, newFreePtr)
            }
            
           >

          |>.insert
          "abi_decode_fromMemory"
          <f
          function abi_decode_fromMemory(headStart, dataEnd)
            {
                if slt(sub(dataEnd, headStart), 0)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
            }
            
           >

          |>.insert
          "abi_encode_uint256_to_uint256"
          <f
          function abi_encode_uint256_to_uint256(value, pos)
            { mstore(pos, value) }
            
           >

          |>.insert
          "abi_encode_uint256"
          <f
          function abi_encode_uint256(headStart, value0) -> tail
            {
                tail := add(headStart, 32)
                abi_encode_uint256_to_uint256(value0, headStart)
            }
            
           >

          |>.insert
          "revert_forward"
          <f
          function revert_forward()
            {
                let pos := mload(64)
                let _1 := returndatasize()
                returndatacopy(pos, 0, _1)
                let _2 := returndatasize()
                revert(pos, _2)
            }
            
           >

          |>.insert
          "abi_decode_t_uint256_fromMemory"
          <f
          function abi_decode_t_uint256_fromMemory(offset, end) -> value
            {
                value := mload(offset)
                validator_revert_uint256(value)
            }
            
           >

          |>.insert
          "abi_decode_uint256_fromMemory"
          <f
          function abi_decode_uint256_fromMemory(headStart, dataEnd) -> value0
            {
                if slt(sub(dataEnd, headStart), 32)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
                value0 := abi_decode_t_uint256_fromMemory(headStart, dataEnd)
            }
            
           >

          |>.insert
          "update_byte_slice_shift"
          <f
          function update_byte_slice_shift(value, toInsert) -> result
            {
                toInsert := toInsert
                result := toInsert
            }
            
           >

          |>.insert
          "update_storage_value_offset_uint256_to_uint256"
          <f
          function update_storage_value_offset_uint256_to_uint256(slot, value)
            {
                let _1 := sload(slot)
                let _2 := update_byte_slice_shift(_1, value)
                sstore(slot, _2)
            }
            
           >

          |>.insert
          "fun_testStoreAndRetrieveExternal"
          <f
          function fun_testStoreAndRetrieveExternal(var_v)
            {
                let _1 := 1
                if iszero(_1)
                {
                    revert_error_0cc013b6b3b6beabea4e3a74a6d380f0df81852ca99887912475e1f66b2a2c20()
                }
                let _2 :=  mload(64)
                mstore(_2,  shl(224, 0x6057361d))
                let _3 := abi_encode_uint256(add(_2, 4), var_v)
                let _4 := gas()
                let _5 := call(_4,  102,  0, _2, sub(_3, _2), _2, 0)
                if iszero(_5) { revert_forward() }
                if _5
                {
                    let _6 := 0
                    if 0 { _6 := returndatasize() }
                    finalize_allocation(_2, _6)
                    abi_decode_fromMemory(_2, add(_2, _6))
                }
                let _7 :=  mload(64)
                mstore(_7,  shl(224, 0x2e64cec1))
                let _8 := add(_7,  4)
                let _9 := gas()
                let _10 := call(_9,  102,  0,  _7, sub( _8,  _7), _7, 32)
                if iszero(_10) { revert_forward() }
                let expr
                if _10
                {
                    let _11 := 32
                    let _12 := returndatasize()
                    if gt(32, _12) { _11 := returndatasize() }
                    finalize_allocation(_7, _11)
                    expr := abi_decode_uint256_fromMemory(_7, add(_7, _11))
                }
                update_storage_value_offset_uint256_to_uint256( 0,  expr)
            }
        
           >


}
  
  
  let callerAccount : Account .Yul :=
    { code := callerCode
    , balance := ⟨1000⟩
    , nonce := ⟨0⟩ 
    , storage := ∅
    , tstorage := ∅
    }
    
    let caller2Code : YulContract := 
    
  {
dispatcher := 
      <s {
                mstore(64, 0x80)
                if iszero(lt(calldatasize(), 4))
                {
                    switch shr(224, calldataload(0))
                    case 0x37cbaee8 {
                        external_fun_testStaticStore()
                    }
                    case 0x5ec1cee6 {
                        external_fun_testStoreAndRetrieveExternal()
                    }
                    case 0x8b1218f9 {
                        external_fun_testStaticRetrieve()
                    }
                }
                revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            } >,
functions := (∅ : Std.TreeMap YulFunctionName Yul.Ast.FunctionDefinition compare)

            |>.insert
          "revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb"
          <f
          function revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
            { revert(0, 0) }
            
           >

          |>.insert
          "revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b"
          <f
          function revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
            { revert(0, 0) }
            
           >

          |>.insert
          "validator_revert_uint256"
          <f
          function validator_revert_uint256(value)
            { if 0 { revert(0, 0) } }
            
           >

          |>.insert
          "abi_decode_uint256"
          <f
          function abi_decode_uint256(offset, end) -> value
            {
                value := calldataload(offset)
                validator_revert_uint256(value)
            }
            
           >

          |>.insert
          "abi_decode_tuple_uint256"
          <f
          function abi_decode_tuple_uint256(headStart, dataEnd) -> value0
            {
                if slt(sub(dataEnd, headStart), 32)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
                value0 := abi_decode_uint256(headStart, dataEnd)
            }
            
           >

          |>.insert
          "abi_encode_uint256_to_uint256"
          <f
          function abi_encode_uint256_to_uint256(value, pos)
            { mstore(pos, value) }
            
           >

          |>.insert
          "abi_encode_uint256"
          <f
          function abi_encode_uint256(headStart, value0) -> tail
            {
                tail := add(headStart, 32)
                abi_encode_uint256_to_uint256(value0, headStart)
            }
            
           >

          |>.insert
          "external_fun_testStaticStore"
          <f
          function external_fun_testStaticStore()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                let _1 := abi_decode_tuple_uint256(4, calldatasize())
                let ret := fun_testStaticStore(_1)
                let memPos := mload(64)
                let _2 := abi_encode_uint256(memPos, ret)
                return(memPos, sub(_2, memPos))
            }
            
           >

          |>.insert
          "external_fun_testStoreAndRetrieveExternal"
          <f
          function external_fun_testStoreAndRetrieveExternal()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                let _1 := abi_decode_tuple_uint256(4, calldatasize())
                fun_testStoreAndRetrieveExternal(_1)
                return(0, 0)
            }
            
           >

          |>.insert
          "abi_decode"
          <f
          function abi_decode(headStart, dataEnd)
            {
                if slt(sub(dataEnd, headStart), 0)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
            }
            
           >

          |>.insert
          "external_fun_testStaticRetrieve"
          <f
          function external_fun_testStaticRetrieve()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                abi_decode(4, calldatasize())
                let ret := fun_testStaticRetrieve()
                let memPos := mload(64)
                let _1 := abi_encode_uint256(memPos, ret)
                return(memPos, sub(_1, memPos))
            }
            
           >

          |>.insert
          "revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74"
          <f
          function revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            { revert(0, 0) }
            
           >

          |>.insert
          "panic_error_0x41"
          <f
          function panic_error_0x41()
            {
                mstore(0, shl(224, 0x4e487b71))
                mstore(4, 0x41)
                revert(0, 0x24)
            }
            
           >

          |>.insert
          "finalize_allocation"
          <f
          function finalize_allocation(memPtr, size)
            {
                let newFreePtr := add(memPtr, and(add(size, 31), not(31)))
                if or(gt(newFreePtr, 0xffffffffffffffff), lt(newFreePtr, memPtr)) { panic_error_0x41() }
                mstore(64, newFreePtr)
            }
            
           >

          |>.insert
          "allocate_memory"
          <f
          function allocate_memory(size) -> memPtr
            {
                memPtr := mload(64)
                finalize_allocation(memPtr, size)
            }
            
           >

          |>.insert
          "array_allocation_size_bytes"
          <f
          function array_allocation_size_bytes(length) -> size
            {
                if gt(length, 0xffffffffffffffff) { panic_error_0x41() }
                size := and(add(length, 31), not(31))
                size := add(size, 0x20)
            }
            
           >

          |>.insert
          "allocate_memory_array_bytes"
          <f
          function allocate_memory_array_bytes(length) -> memPtr
            {
                let _1 := array_allocation_size_bytes(length)
                memPtr := allocate_memory(_1)
                mstore(memPtr, length)
            }
            
           >

          |>.insert
          "extract_returndata"
          <f
          function extract_returndata() -> data
            {
                let _1 := returndatasize()
                switch _1
                case 0 { data := 96 }
                default {
                    let _2 := returndatasize()
                    data := allocate_memory_array_bytes(_2)
                    let _3 := returndatasize()
                    returndatacopy(add(data, 0x20), 0, _3)
                }
            }
            
           >

          |>.insert
          "abi_decode_t_uint256_fromMemory"
          <f
          function abi_decode_t_uint256_fromMemory(offset, end) -> value
            {
                value := mload(offset)
                validator_revert_uint256(value)
            }
            
           >

          |>.insert
          "abi_decode_uint256_fromMemory"
          <f
          function abi_decode_uint256_fromMemory(headStart, dataEnd) -> value0
            {
                if slt(sub(dataEnd, headStart), 32)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
                value0 := abi_decode_t_uint256_fromMemory(headStart, dataEnd)
            }
            
           >

          |>.insert
          "update_byte_slice_shift"
          <f
          function update_byte_slice_shift(value, toInsert) -> result
            {
                toInsert := toInsert
                result := toInsert
            }
            
           >

          |>.insert
          "update_storage_value_offset_uint256_to_uint256"
          <f
          function update_storage_value_offset_uint256_to_uint256(slot, value)
            {
                let _1 := sload(slot)
                let _2 := update_byte_slice_shift(_1, value)
                sstore(slot, _2)
            }
            
           >

          |>.insert
          "fun_testStaticStore"
          <f
          function fun_testStaticStore(var_value) -> var
            {
                var :=  0
                let expr_105_mpos :=  mload(64)
                let _1 := 0x20
                let _2 := add(expr_105_mpos, _1)
                mstore(_2, shl(224, 0x6057361d))
                _2 := add(expr_105_mpos, 36)
                let _3 := abi_encode_uint256(_2, var_value)
                mstore(expr_105_mpos, add(sub(_3, expr_105_mpos),  not(31)))
                finalize_allocation(expr_105_mpos, sub(_3, expr_105_mpos))
                let _4 := mload(expr_105_mpos)
                let _5 := gas()
                pop(staticcall(_5,  102,  add(expr_105_mpos, _1), _4, 0, 0))
                let expr_106_component_2_mpos := extract_returndata()
                let _6 := mload( expr_106_component_2_mpos)
                let expr := abi_decode_uint256_fromMemory(add(expr_106_component_2_mpos, _1), add(add(expr_106_component_2_mpos,  _6),  _1))
                update_storage_value_offset_uint256_to_uint256( 0,  expr)
            }
            
           >

          |>.insert
          "revert_error_0cc013b6b3b6beabea4e3a74a6d380f0df81852ca99887912475e1f66b2a2c20"
          <f
          function revert_error_0cc013b6b3b6beabea4e3a74a6d380f0df81852ca99887912475e1f66b2a2c20()
            { revert(0, 0) }
            
           >

          |>.insert
          "abi_decode_fromMemory"
          <f
          function abi_decode_fromMemory(headStart, dataEnd)
            {
                if slt(sub(dataEnd, headStart), 0)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
            }
            
           >

          |>.insert
          "revert_forward"
          <f
          function revert_forward()
            {
                let pos := mload(64)
                let _1 := returndatasize()
                returndatacopy(pos, 0, _1)
                let _2 := returndatasize()
                revert(pos, _2)
            }
            
           >

          |>.insert
          "fun_testStoreAndRetrieveExternal"
          <f
          function fun_testStoreAndRetrieveExternal(var_v)
            {
                let _1 := extcodesize( 102)
                if iszero(_1)
                {
                    revert_error_0cc013b6b3b6beabea4e3a74a6d380f0df81852ca99887912475e1f66b2a2c20()
                }
                let _2 :=  mload(64)
                mstore(_2,  shl(224, 0x6057361d))
                let _3 := abi_encode_uint256(add(_2, 4), var_v)
                let _4 := gas()
                let _5 := call(_4,  102,  0, _2, sub(_3, _2), _2, 0)
                if iszero(_5) { revert_forward() }
                if _5
                {
                    let _6 := 0
                    if 0 { _6 := returndatasize() }
                    finalize_allocation(_2, _6)
                    abi_decode_fromMemory(_2, add(_2, _6))
                }
                let _7 :=  mload(64)
                mstore(_7,  shl(224, 0x2e64cec1))
                let _8 := add(_7,  4)
                let _9 := gas()
                let _10 := call(_9,  102,  0,  _7, sub( _8,  _7), _7, 32)
                if iszero(_10) { revert_forward() }
                let expr
                if _10
                {
                    let _11 := 32
                    let _12 := returndatasize()
                    if gt(32, _12) { _11 := returndatasize() }
                    finalize_allocation(_7, _11)
                    expr := abi_decode_uint256_fromMemory(_7, add(_7, _11))
                }
                update_storage_value_offset_uint256_to_uint256( 0,  expr)
            }
            
           >

          |>.insert
          "fun_testStaticRetrieve"
          <f
          function fun_testStaticRetrieve() -> var_
            {
                var_ :=  0
                let expr_mpos :=  mload(64)
                let _1 := 0x20
                let _2 := add(expr_mpos, _1)
                mstore(_2,  shl(224, 0x2e64cec1))
                _2 := add(expr_mpos, 36)
                mstore(expr_mpos, add(sub(_2, expr_mpos),  not(31)))
                finalize_allocation(expr_mpos, sub(_2, expr_mpos))
                let _3 := mload(expr_mpos)
                let _4 := gas()
                pop(staticcall(_4,  102,  add(expr_mpos, _1), _3, 0, 0))
                let expr_component_mpos := extract_returndata()
                let _5 := mload( expr_component_mpos)
                let expr := abi_decode_uint256_fromMemory(add(expr_component_mpos, _1), add(add(expr_component_mpos,  _5),  _1))
                update_storage_value_offset_uint256_to_uint256( 0,  expr)
            }
        
           >


}
    
    let caller2Account : Account .Yul :=
    { code := caller2Code
    , balance := ⟨1000⟩
    , nonce := ⟨0⟩ 
    , storage := ∅
    , tstorage := ∅
    }
 
 let storage2Code : YulContract := 
 
 {
dispatcher := 
      <s {
                mstore(64, 0x80)
                if iszero(lt(calldatasize(), 4))
                {
                    if eq(0x2a24ab1f, shr(224, calldataload(0))) { external_fun_store5() }
                }
                revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            } >,
functions := (∅ : Std.TreeMap YulFunctionName Yul.Ast.FunctionDefinition compare)

            |>.insert
          "revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb"
          <f
          function revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
            { revert(0, 0) }
            
           >

          |>.insert
          "revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b"
          <f
          function revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
            { revert(0, 0) }
            
           >

          |>.insert
          "abi_decode"
          <f
          function abi_decode(headStart, dataEnd)
            {
                if slt(sub(dataEnd, headStart), 0)
                {
                    revert_error_dbdddcbe895c83990c08b3492a0e83918d802a52331272ac6fdb6a7c4aea3b1b()
                }
            }
            
           >

          |>.insert
          "external_fun_store5"
          <f
          function external_fun_store5()
            {
                if callvalue()
                {
                    revert_error_ca66f745a3ce8ff40e2ccaf1ad45db7774001b90d25810abd9040049be7bf4bb()
                }
                abi_decode(4, calldatasize())
                fun_store5()
                return(0, 0)
            }
            
           >

          |>.insert
          "revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74"
          <f
          function revert_error_42b3090547df1d2001c96683413b8cf91c1b902ef5e3cb8d9f6f304cf7446f74()
            { revert(0, 0) }
            
           >

          |>.insert
          "update_byte_slice_shift"
          <f
          function update_byte_slice_shift(value, toInsert) -> result
            {
                toInsert := toInsert
                result := toInsert
            }
            
           >

          |>.insert
          "update_storage_value_offset_uint256_to_uint256"
          <f
          function update_storage_value_offset_uint256_to_uint256(slot, value)
            {
                let _1 := sload(slot)
                let _2 := update_byte_slice_shift(_1, value)
                sstore(slot, _2)
            }
            
           >

          |>.insert
          "fun_store5"
          <f
          function fun_store5()
            {
                update_storage_value_offset_uint256_to_uint256(0x00,  0x05)
            }
        
           >


}

let storage2Account : Account .Yul :=
    { code := storage2Code
    , balance := ⟨1000⟩
    , nonce := ⟨0⟩ 
    , storage := ∅
    , tstorage := ∅
    }
    
  let accountMap : AccountMap .Yul := Std.TreeMap.insert ∅ storageAddress storageAccount
                                      |>.insert callerAddress callerAccount
                                      |>.insert caller2Address caller2Account
                                      |>.insert storage2Address storage2Account
  let sharedState : SharedState .Yul :=
    { accountMap := accountMap
    , σ₀ := ∅
    , totalGasUsedInBlock := 0
    , transactionReceipts := #[]
    , substate := Inhabited.default
    , executionEnv := 
        { calldata := ByteArray.mk #[]
        , code := Inhabited.default
        , codeOwner := callerAddress
        , source := Inhabited.default
        , weiValue := ⟨0⟩
        , sender := Inhabited.default
        , gasPrice := 0
        , header := (Inhabited.default : BlockHeader)
        , depth := 0
        , perm := true
        , blobVersionedHashes := []
        }
    , blocks := ∅
    , genesisBlockHeader := Inhabited.default
    , createdAccounts := ∅
    , gasAvailable := ⟨0⟩
    , activeWords := ⟨0⟩
    , memory := ByteArray.mk #[]
    , returnData := ByteArray.mk #[]
    , H_return := ByteArray.mk #[]
    }
  Yul.State.Ok sharedState ∅
    
def test₁ :=
  let expr : Expr := .Call (Sum.inr "fun_testStoreAndRetrieveExternal") [.Lit ⟨42⟩]
  match (exec 99 (.ExprStmtCall expr) .none stateEg₁) with
  | .error e => repr e
  | .ok s => s!"{s.toSharedState.accountMap.toList.map (fun (a : AccountAddress × Account .Yul) => repr a.1 ++ " " ++ repr a.2.storage.toList)}"

def stateEg₂ : Yul.State :=
  Yul.State.Ok {stateEg₁.toSharedState with executionEnv := {stateEg₁.toSharedState.executionEnv with codeOwner := caller2Address, perm := true}} Inhabited.default
  
def test₂ :=
  let expr : Expr := .Call (Sum.inr "fun_testStaticRetrieve") []
  match (exec 99 (.Let ["_ret"] (.some expr)) .none stateEg₂) with
  | .error e => repr e
  | .ok s => s!"{s.toSharedState.accountMap.toList.map (fun (a : AccountAddress × Account .Yul) => repr a.1 ++ " " ++ repr a.2.storage.toList)}"

/-- `fun_testStaticStore` STATICCALLs a contract that writes storage. The write is a
static-mode violation of the child frame only (EIP-214): the STATICCALL returns 0 with
empty returndata, and the caller's ABI decoding of that empty returndata reverts. -/
def test₃ :=
  let expr : Expr := .Call (Sum.inr "fun_testStaticStore") [.Lit ⟨42⟩]
  match (exec 99 (.Let ["_ret"] (.some expr)) .none stateEg₂) with
  | .error e => repr e
  | .ok s => s!"{s.toSharedState.accountMap.toList.map (fun (a : AccountAddress × Account .Yul) => repr a.1 ++ " " ++ repr a.2.storage.toList)}"

def stateEg₄ : Yul.State :=
  Yul.State.Ok {stateEg₁.toSharedState with executionEnv := {stateEg₁.toSharedState.executionEnv with codeOwner := storageAddress, perm := true}} Inhabited.default


def test₄ :=
  let expr : Expr := .Call (Sum.inr "fun_storageDelegateCallTest") []
  match (exec 99 (.ExprStmtCall expr) .none stateEg₄) with
  | .error e => repr e
  | .ok s => s!"{s.toSharedState.accountMap.toList.map (fun (a : AccountAddress × Account .Yul) => repr a.1 ++ " " ++ repr a.2.storage.toList)}"

def test₅ :=
  let expr : Expr := .Call (Sum.inr "fun_storageCallCodeTest") []
  match (exec 99 (.ExprStmtCall expr) .none stateEg₄) with
  | .error e => repr e
  | .ok s => s!"{s.toSharedState.accountMap.toList.map (fun (a : AccountAddress × Account .Yul) => repr a.1 ++ " " ++ repr a.2.storage.toList)}"

/-- EIP-211: `RETURNDATACOPY` past the end of the (here empty) return-data
buffer is an exceptional halt. -/
def test₆ :=
  match primCall 99 stateEg₁ .RETURNDATACOPY [⟨0⟩, ⟨0⟩, ⟨32⟩] with
  | .error e => repr e
  | .ok _ => "ok"

/-- A zero-length `RETURNDATACOPY` at offset 0 stays in bounds. -/
def test₇ :=
  match primCall 99 stateEg₁ .RETURNDATACOPY [⟨0⟩, ⟨0⟩, ⟨0⟩] with
  | .error e => repr e
  | .ok _ => "ok"

/-- EIP-140: `REVERT` returns `memory[offset, offset + size)` (here 4 zero bytes, as memory
is empty and expands with zeroes). -/
def test₈ :=
  match primCall 99 stateEg₁ .REVERT [⟨0⟩, ⟨4⟩] with
  | .error (.Revert data) => s!"Revert {data.data.toList}"
  | .error e => s!"{repr e}"
  | .ok _ => "ok"

/-- EIP-140/EIP-211: a reverted child call makes the revert data the caller's returndata,
copies `min(outSize, ‖data‖)` of it to the output area, and pushes 0. -/
def test₉ :=
  let code : YulContract := { functions := ∅, dispatcher := <s {
    mstore8(0, 1)
    mstore8(1, 2)
    mstore8(2, 3)
    revert(0, 3)
  } > }
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let account : Account .Yul := { (Inhabited.default : Account .Yul) with code }
  let parent := stateEg₁.toSharedState
  let parent := { parent with accountMap := parent.accountMap.insert target account }
  match primCall 99 (.Ok parent ∅) .CALL [⟨0⟩, targetAddress, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨2⟩] with
  | .error e => s!"{repr e}"
  | .ok (s, v) =>
    s!"{s.toMachineState.returnData.data.toList} {s.toMachineState.memory.data.toList} {v.map (fun (l : Literal) => l.toNat)}"

/-- EIP-214: a child call that violates static mode only fails the child: the caller gets
0, its returndata is empty, and its output area is untouched. -/
def test₁₀ :=
  let code : YulContract := { functions := ∅, dispatcher := <s { sstore(0, 1) } > }
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let account : Account .Yul := { (Inhabited.default : Account .Yul) with code }
  let parent := stateEg₁.toSharedState
  let parent := { parent with
    returnData := ⟨#[99]⟩,
    accountMap := parent.accountMap.insert target account }
  match primCall 99 (.Ok parent ∅) .STATICCALL [⟨0⟩, targetAddress, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨2⟩] with
  | .error e => s!"{repr e}"
  | .ok (s, v) =>
    s!"{s.toMachineState.returnData.data.toList} {s.toMachineState.memory.size} {v.map (fun (l : Literal) => l.toNat)}"

def allCallOps : List PrimOp :=
  [.CALL, .STATICCALL, .CALLCODE, .DELEGATECALL]

def callOpName : PrimOp → String
  | .CALL => "CALL"
  | .STATICCALL => "STATICCALL"
  | .CALLCODE => "CALLCODE"
  | .DELEGATECALL => "DELEGATECALL"
  | op => toString op

def callArgs (op : PrimOp) (target value inOffset inSize outOffset outSize : Literal) :
    List Literal :=
  let valueArg : List Literal := if op == .CALL || op == .CALLCODE then [value] else []
  [⟨0⟩, target] ++ valueArg ++ [inOffset, inSize, outOffset, outSize]

def contractAccount (dispatcher : Stmt) : Account .Yul :=
  { (Inhabited.default : Account .Yul) with code := { functions := ∅, dispatcher } }

/-- The output range sets the parent's `MSIZE` on success, and the input range reaches farther
when reverting. The child expands its own memory before `mload(0)` so a leaked parent byte at
offset 0 would be readable, then writes above both ranges to verify separate child `MSIZE`. -/
def callFrameTest (op : PrimOp) (reverts : Bool) : Bool := Id.run do
  let dispatcher := <s {
    let memorySize := msize()
    let returnDataSize := returndatasize()
    mstore8(32, 1)
    let initialData := or(or(memorySize, returnDataSize), mload(0))
    mstore8(0, 42)
    mstore8(1, iszero(iszero(initialData)))
    mstore8(511, 1)
    if calldatasize() { revert(0, 2) }
    return(0, 2)
  } >
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let parent := stateEg₁.toSharedState
  let parent := { parent with
    memory := ⟨#[11]⟩, activeWords := ⟨2⟩, returnData := ⟨#[99]⟩,
    accountMap := parent.accountMap.insert target (contractAccount dispatcher) }
  let inputOffset : Literal := ⟨288⟩
  let inputSize : Literal := ⟨if reverts then 1 else 0⟩
  let outputOffset : Literal := ⟨130⟩
  let outputSize : Literal := ⟨34⟩
  let args := callArgs op targetAddress ⟨0⟩ inputOffset inputSize outputOffset outputSize
  let .ok (.Ok afterCall _, [status]) := primCall 99 (.Ok parent ∅) op args | return false
  return status.toNat == (if reverts then 0 else 1) &&
    afterCall.activeWords.toNat == (if reverts then 10 else 6) &&
    afterCall.returnData.data == #[42, 0] &&
    afterCall.memory.data == #[11] ++ Array.replicate (outputOffset.toNat - 1) 0 ++ #[42, 0] &&
    afterCall.substate.accessedAccounts.contains target &&
    (afterCall.toMachineState.mload outputOffset).1 == UInt256.ofNat (42 * 2 ^ 248)

/-- Output slicing copies `min(outSize, data.size)` bytes into parent memory without overwriting
surrounding bytes, exposes the full child output in `returnData`, and expands `activeWords` from
`outOffset` and `outSize` only when `outSize ≠ 0`. -/
def callOutputSliceTest : Bool := Id.run do
  let dispatcher := <s {
    mstore8(0, 10)
    mstore8(1, 20)
    mstore8(2, 30)
    mstore8(3, 40)
    if calldatasize() { revert(0, 4) }
    return(0, 4)
  } >
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let base := stateEg₁.toSharedState
  let parent := { base with
    memory := ⟨#[1, 2, 3, 4, 5, 6]⟩, activeWords := ⟨1⟩,
    accountMap := base.accountMap.insert target (contractAccount dispatcher) }
  let runCase (op : PrimOp) (reverts : Bool) (outOffset outSize : Literal)
      (expectedMemory : Array UInt8) (expectedWords : Nat) : Bool :=
    let inSize : Literal := ⟨if reverts then 1 else 0⟩
    let args := callArgs op targetAddress ⟨0⟩ ⟨0⟩ inSize outOffset outSize
    match primCall 99 (.Ok parent ∅) op args with
    | .ok (.Ok afterCall _, [status]) =>
      status.toNat == (if reverts then 0 else 1) &&
      afterCall.memory.data == expectedMemory &&
      afterCall.returnData.data == #[10, 20, 30, 40] &&
      afterCall.activeWords.toNat == expectedWords
    | _ => false
  return allCallOps.all fun op =>
    [false, true].all fun reverts =>
      runCase op reverts ⟨1⟩ ⟨2⟩ #[1, 10, 20, 4, 5, 6] 1 &&
      runCase op reverts ⟨1000⟩ ⟨0⟩ #[1, 2, 3, 4, 5, 6] 1 &&
      runCase op reverts ⟨1⟩ ⟨100⟩ #[1, 10, 20, 30, 40, 6] 4

/-- Calls that return before child execution still expand parent memory, clear `returnData`, and
mark the target account accessed without altering `accountMap`. -/
def callEarlyReturnTest : Bool := Id.run do
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let absentAddress : Literal := ⟨99⟩
  let absentTarget := AccountAddress.ofUInt256 absentAddress
  let base := stateEg₁.toSharedState
  let withTarget := { base with
    returnData := ⟨#[99]⟩,
    accountMap := base.accountMap.insert target (contractAccount <s { sstore(0, 1) } >) }
  let checkEarly (parent : SharedState .Yul) (op : PrimOp)
      (addr value inOff inSz outOff outSz : Literal) (expectedStatus : Nat) : Bool :=
    let args := callArgs op addr value inOff inSz outOff outSz
    match primCall 99 (.Ok parent ∅) op args with
    | .ok (.Ok afterCall _, [status]) =>
      status.toNat == expectedStatus &&
      afterCall.activeWords.toNat == 10 &&
      afterCall.returnData.data == #[] &&
      afterCall.substate.accessedAccounts.contains (AccountAddress.ofUInt256 addr) &&
      afterCall.accountMap == parent.accountMap
    | _ => false
  let insufficientBalance :=
    ([.CALL, .CALLCODE] : List PrimOp).all fun op =>
      checkEarly withTarget op targetAddress ⟨9999⟩ ⟨288⟩ ⟨1⟩ ⟨0⟩ ⟨0⟩ 0
  let deepParent := { withTarget with executionEnv := { withTarget.executionEnv with depth := 1024 } }
  let depthLimit :=
    allCallOps.all fun op =>
      checkEarly deepParent op targetAddress ⟨1⟩ ⟨0⟩ ⟨0⟩ ⟨288⟩ ⟨1⟩ 0
  let absentParent := { base with returnData := ⟨#[99]⟩ }
  let absentAccount :=
    (absentParent.accountMap.get? absentTarget).isNone &&
    allCallOps.all fun op =>
      checkEarly absentParent op absentAddress ⟨0⟩ ⟨288⟩ ⟨1⟩ ⟨0⟩ ⟨0⟩ 1
  return insufficientBalance && depthLimit && absentAccount

/-- A child `returndatacopy` past the end of return data fails only the child, rolls back
`accountMap`, clears parent `returnData`, expands parent memory, and records target access. -/
def callChildOobReturnDataCopyTest : Bool := Id.run do
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let runCase (op : PrimOp) (dispatcher : Stmt) : Bool :=
    let base := stateEg₁.toSharedState
    let parent := { base with
      executionEnv := { base.executionEnv with perm := true },
      returnData := ⟨#[99]⟩,
      accountMap := base.accountMap.insert target (contractAccount dispatcher) }
    let args := callArgs op targetAddress ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨288⟩ ⟨1⟩
    match primCall 99 (.Ok parent ∅) op args with
    | .ok (.Ok afterCall _, [status]) =>
      status.toNat == 0 &&
      afterCall.accountMap == parent.accountMap &&
      afterCall.returnData.data == #[] &&
      afterCall.activeWords.toNat == 10 &&
      afterCall.substate.accessedAccounts.contains target
    | _ => false
  let sstoreThenOob := <s {
    sstore(0, 1)
    returndatacopy(0, 0, 1)
  } >
  let oobOnly := <s {
    returndatacopy(0, 0, 1)
  } >
  return allCallOps.all (fun op => runCase op sstoreThenOob) &&
    runCase .STATICCALL oobOnly

/-- Under EIP-214, `CALLCODE` with nonzero value succeeds in static mode because it transfers
no value across accounts, while the child still inherits `perm = false`. -/
def callcodeStaticValueTest : Bool := Id.run do
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let base := stateEg₁.toSharedState
  let staticBase := { base with
    executionEnv := { base.executionEnv with perm := false },
    returnData := ⟨#[99]⟩ }
  let args := callArgs .CALLCODE targetAddress ⟨1⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
  let readValueParent := { staticBase with
    accountMap := staticBase.accountMap.insert target (contractAccount <s {
      mstore(0, callvalue())
      return(0, 32)
    } >) }
  let readValueOk :=
    match primCall 99 (.Ok readValueParent ∅) .CALLCODE args with
    | .ok (.Ok afterCall _, [status]) =>
      status.toNat == 1 &&
      afterCall.returnData.data == (⟨1⟩ : UInt256).toByteArray.data &&
      afterCall.accountMap == readValueParent.accountMap
    | _ => false
  let writeParent := { staticBase with
    accountMap := staticBase.accountMap.insert target (contractAccount <s {
      sstore(0, 1)
    } >) }
  let writeBlocked :=
    match primCall 99 (.Ok writeParent ∅) .CALLCODE args with
    | .ok (.Ok afterCall _, [status]) =>
      status.toNat == 0 &&
      afterCall.returnData.data == #[] &&
      afterCall.accountMap == writeParent.accountMap
    | _ => false
  return readValueOk && writeBlocked

/-- `CALL` and `CALLCODE` with zero value succeed even when `codeOwner` is absent from
`accountMap`, while `CALL` with positive value to an absent target inserts it and moves wei. -/
def callZeroValueAndTransferTest : Bool := Id.run do
  let base := stateEg₁.toSharedState
  let targetAddress : Literal := ⟨32⟩
  let target := AccountAddress.ofUInt256 targetAddress
  let absentCaller := AccountAddress.ofUInt256 ⟨77⟩
  let absentCallerParent := { base with
    executionEnv := { base.executionEnv with codeOwner := absentCaller },
    accountMap := base.accountMap.insert target (contractAccount <s { return(0, 0) } >) }
  let zeroValueOk :=
    (absentCallerParent.accountMap.get? absentCaller).isNone &&
    ([.CALL, .CALLCODE] : List PrimOp).all fun op =>
      let args := callArgs op targetAddress ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
      match primCall 99 (.Ok absentCallerParent ∅) op args with
      | .ok (.Ok afterCall _, [status]) =>
        status.toNat == 1 && afterCall.accountMap == absentCallerParent.accountMap
      | _ => false
  let absentTargetAddress : Literal := ⟨99⟩
  let absentTarget := AccountAddress.ofUInt256 absentTargetAddress
  let some callerBefore := base.accountMap.get? base.executionEnv.codeOwner | return false
  let transferArgs := callArgs .CALL absentTargetAddress ⟨1⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
  let transferOk :=
    (base.accountMap.get? absentTarget).isNone &&
    match primCall 99 (.Ok base ∅) .CALL transferArgs with
    | .ok (.Ok afterCall _, [status]) =>
      match afterCall.accountMap.get? absentTarget,
            afterCall.accountMap.get? base.executionEnv.codeOwner with
      | .some created, .some callerAfter =>
        status.toNat == 1 &&
        created.balance == ⟨1⟩ &&
        callerAfter.balance == callerBefore.balance - ⟨1⟩
      | _, _ => false
    | _ => false
  return zeroValueOk && transferOk

/-- Message calls reject argument lists longer than their EVM arity. -/
def callExtraArgsRejectedTest : Bool :=
  allCallOps.all fun op =>
    let extraArgs := callArgs op ⟨32⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ++ [⟨0⟩]
    match primCall 99 stateEg₁ op extraArgs with
    | .error .InvalidArguments => true
    | _ => false

/-- When `activeWords = 2²⁵¹`, `activeWords ⋅ 32` wraps to `0` in `UInt256`, while `lookupMemory`
compares in `Nat` and still reads byte 0. -/
def lookupMemoryHighActiveWordsTest : Bool := Id.run do
  let base := stateEg₁.toSharedState
  let parent := { base with
    memory := ⟨#[11]⟩,
    executionEnv := { base.executionEnv with depth := 1024 } }
  let inOffset := UInt256.ofNat (UInt256.size - 1)
  let args := callArgs .STATICCALL ⟨32⟩ ⟨0⟩ inOffset ⟨1⟩ ⟨0⟩ ⟨0⟩
  let .ok (.Ok afterCall _, [status]) := primCall 99 (.Ok parent ∅) .STATICCALL args | return false
  return status.toNat == 0 &&
    afterCall.activeWords.toNat == 2 ^ 251 &&
    afterCall.toMachineState.lookupMemory ⟨0⟩ == UInt256.ofNat (11 * 2 ^ 248)

/-- Leaving a function before assigning every return variable returns `0` for unassigned slots
without panicking. -/
def leaveUnassignedReturnTest : Bool :=
  let fEarly : FunctionDefinition := <f
    function early(flag) -> a, b {
      a := 7
      if flag { leave }
      b := 9
    }
  >
  let code : YulContract := {
    dispatcher := <s { } >,
    functions := (∅ : Std.TreeMap YulFunctionName FunctionDefinition compare).insert "early" fEarly
  }
  let base := stateEg₁.toSharedState
  let owner := base.executionEnv.codeOwner
  let acct : Account .Yul := { (Inhabited.default : Account .Yul) with code }
  let sh := { base with accountMap := base.accountMap.insert owner acct }
  let earlyOk :=
    match exec 40 (<s { let x, y := early(1) } >) .none (.Ok sh ∅) with
    | .ok s => s.lookup? "x" == some ⟨7⟩ && s.lookup? "y" == some ⟨0⟩
    | .error _ => false
  let fullOk :=
    match exec 40 (<s { let x, y := early(0) } >) .none (.Ok sh ∅) with
    | .ok s => s.lookup? "x" == some ⟨7⟩ && s.lookup? "y" == some ⟨9⟩
    | .error _ => false
  earlyOk && fullOk

/-- `for` loops execute `post` after `continue`, exit the loop on `break`, and exit the enclosing
function without running `post` on `leave`. -/
def forLoopControlFlowTest : Bool :=
  let fLoop : FunctionDefinition := <f
    function loopSum(stopAt) -> acc {
      let i := 0
      for { } lt(i, 6) { i := add(i, 1) } {
        if eq(i, 2) { continue }
        if eq(i, stopAt) { break }
        if eq(i, 4) { leave }
        acc := add(acc, i)
      }
      acc := add(acc, 100)
    }
  >
  let code : YulContract := {
    dispatcher := <s { } >,
    functions := (∅ : Std.TreeMap YulFunctionName FunctionDefinition compare).insert "loopSum" fLoop
  }
  let base := stateEg₁.toSharedState
  let owner := base.executionEnv.codeOwner
  let acct : Account .Yul := { (Inhabited.default : Account .Yul) with code }
  let sh := { base with accountMap := base.accountMap.insert owner acct }
  let breakOk :=
    match call 200 [⟨4⟩] (.some "loopSum") .none (.Ok sh ∅) with
    | .ok (_, [res]) => res == ⟨104⟩
    | _ => false
  let leaveOk :=
    match call 200 [⟨99⟩] (.some "loopSum") .none (.Ok sh ∅) with
    | .ok (_, [res]) => res == ⟨4⟩
    | _ => false
  breakOk && leaveOk

/-- `for` loops with a nonempty initializer execute `pre` once in a scope visible to `cond`,
`post`, and `body`, and honor early `leave` and `revert` inside `pre` before `cond`/`body`/`post`. -/
def forLoopInitTest : Bool :=
  let fSum : FunctionDefinition := <f
    function sumInit() -> acc {
      for { let i := 0 } lt(i, 5) { i := add(i, 1) } {
        acc := add(acc, i)
      }
    }
  >
  let fFailCond : FunctionDefinition := <f
    function failCond() -> c {
      revert(0, 1)
    }
  >
  let fLeavePre : FunctionDefinition := <f
    function leavePre() -> acc {
      for { acc := 77 leave } failCond() { revert(0, 3) } {
        revert(0, 2)
      }
      acc := 123
    }
  >
  let fRevertPre : FunctionDefinition := <f
    function revertPre() -> acc {
      for { mstore(0, 55) revert(0, 32) } failCond() { revert(0, 3) } {
        revert(0, 2)
      }
      acc := 123
    }
  >
  let funcs : Std.TreeMap YulFunctionName FunctionDefinition compare :=
    (∅ : Std.TreeMap YulFunctionName FunctionDefinition compare)
      |>.insert "sumInit" fSum
      |>.insert "failCond" fFailCond
      |>.insert "leavePre" fLeavePre
      |>.insert "revertPre" fRevertPre
  let code : YulContract := { dispatcher := <s { } >, functions := funcs }
  let base := stateEg₁.toSharedState
  let owner := base.executionEnv.codeOwner
  let acct : Account .Yul := { (Inhabited.default : Account .Yul) with code }
  let sh := { base with accountMap := base.accountMap.insert owner acct }
  let sumOk :=
    match call 200 [] (.some "sumInit") .none (.Ok sh ∅) with
    | .ok (_, [res]) => res == ⟨10⟩
    | _ => false
  let leavePreOk :=
    match call 200 [] (.some "leavePre") .none (.Ok sh ∅) with
    | .ok (_, [res]) => res == ⟨77⟩
    | _ => false
  let revertPreOk :=
    match call 200 [] (.some "revertPre") .none (.Ok sh ∅) with
    | .error (.Revert data) => data == (⟨55⟩ : UInt256).toByteArray
    | _ => false
  sumOk && leavePreOk && revertPreOk

/-- The six Yul functions that solc 0.8.34 emits with `--ir` for the Solidity function

```solidity
function sumFrom(uint256 first, uint256 bound) internal pure returns (uint256 r) {
    for (uint256 i = first; i < bound; ++i) {
        r += i;
    }
}
```

with the comments removed. The initializer of the loop declares the loop variable from a
parameter. -/
private def solcSumFromFunctions : List (String × FunctionDefinition) := [
  ("cleanup_t_uint256", <f
      function cleanup_t_uint256(value) -> cleaned {
          cleaned := value
      }
  >),
  ("zero_value_for_split_t_uint256", <f
      function zero_value_for_split_t_uint256() -> ret {
          ret := 0
      }
  >),
  ("increment_wrapping_t_uint256", <f
      function increment_wrapping_t_uint256(value) -> ret {
          ret := cleanup_t_uint256(add(value, 1))
      }
  >),
  ("panic_error_0x11", <f
      function panic_error_0x11() {
          mstore(0, 35408467139433450592217433187231851964531694900788300625387963629091585785856)
          mstore(4, 0x11)
          revert(0, 0x24)
      }
  >),
  ("checked_add_t_uint256", <f
      function checked_add_t_uint256(x, y) -> sum {
          x := cleanup_t_uint256(x)
          y := cleanup_t_uint256(y)
          sum := add(x, y)

          if gt(x, sum) { panic_error_0x11() }

      }
  >),
  ("fun_sumFrom_27", <f
      function fun_sumFrom_27(var_first_3, var_bound_5) -> var_r_8 {
          let zero_t_uint256_4 := zero_value_for_split_t_uint256()
          var_r_8 := zero_t_uint256_4

          for {
              let _5 := var_first_3
              let expr_12 := _5
              let var_i_11 := expr_12
              } 1 {
              let _7 := var_i_11
              let _6 := increment_wrapping_t_uint256(_7)
              var_i_11 := _6
              let expr_18 := _6
          }
          {
              let _8 := var_i_11
              let expr_14 := _8
              let _9 := var_bound_5
              let expr_15 := _9
              let expr_16 := lt(cleanup_t_uint256(expr_14), cleanup_t_uint256(expr_15))
              if iszero(expr_16) { break }
              let _10 := var_i_11
              let expr_21 := _10
              let _11 := var_r_8
              let expr_22 := checked_add_t_uint256(_11, expr_21)

              var_r_8 := expr_22
          }

      }
  >)
]

/-- The solc output for `sumFrom` returns 0 when `bound ≤ first`. Otherwise, it returns
`first + (first + 1) + ⋯ + (bound − 1)` if the sum fits in `uint256` and reverts if it overflows. -/
def forLoopSolcOutputTest : Bool :=
  let funcs : Std.TreeMap YulFunctionName FunctionDefinition compare :=
    solcSumFromFunctions.foldl (fun m (name, f) => m.insert name f) ∅
  let code : YulContract := { dispatcher := <s { } >, functions := funcs }
  let base := stateEg₁.toSharedState
  let owner := base.executionEnv.codeOwner
  let acct : Account .Yul := { (Inhabited.default : Account .Yul) with code }
  let sh := { base with accountMap := base.accountMap.insert owner acct }
  [(0, 0, 0), (5, 3, 0), (0, 5, 10), (3, 7, 18)].all fun (first, bound, expected) =>
    match call 400 [UInt256.ofNat first, UInt256.ofNat bound] (.some "fun_sumFrom_27") .none
        (.Ok sh ∅) with
    | .ok (_, [res]) => res == UInt256.ofNat expected
    | _ => false

/-- A `switch` without a `default` branch falls through unchanged when no case matches. -/
def defaultlessSwitchFallthroughTest : Bool :=
  let prog : Stmt := <s {
    let x := 10
    switch x
    case 1 { x := 100 }
    case 2 { x := 200 }
    x := add(x, 5)
  } >
  match exec 40 prog .none stateEg₁ with
  | .ok s => s.lookup? "x" == some ⟨15⟩
  | .error _ => false

/-- `selfdestruct` halts execution before subsequent statements and follows EIP-6780: only
contracts in `createdAccounts` enter `selfDestructSet` and burn self-targeted balances. -/
def selfdestructEip6780Test : Bool :=
  let base := stateEg₁.toSharedState
  let selfAddr := base.executionEnv.codeOwner
  let benLit : Literal := ⟨50⟩
  let benAddr := AccountAddress.ofUInt256 benLit
  let benAcct : Account .Yul := { (Inhabited.default : Account .Yul) with balance := ⟨250⟩ }
  let shBase := { base with accountMap := base.accountMap.insert benAddr benAcct }
  let progToOther : Stmt := <s {
    selfdestruct(50)
    sstore(0, 99)
  } >
  let progToSelf : Stmt := <s {
    selfdestruct(101)
    sstore(0, 99)
  } >
  let slot0 (sh : SharedState .Yul) : UInt256 :=
    (sh.accountMap.get? selfAddr).option ⟨0⟩ (fun a => a.storage.getD ⟨0⟩ ⟨0⟩)
  let balOf (sh : SharedState .Yul) (a : AccountAddress) : UInt256 :=
    (sh.accountMap.get? a).option ⟨0⟩ (·.balance)
  let notCreatedOtherOk :=
    match exec 40 progToOther .none (.Ok shBase ∅) with
    | .error (.YulHalt (.Ok after _) _) =>
      slot0 after == ⟨0⟩ &&
      !after.substate.selfDestructSet.contains selfAddr &&
      after.substate.accessedAccounts.contains benAddr &&
      balOf after selfAddr == ⟨0⟩ &&
      balOf after benAddr == ⟨1250⟩
    | _ => false
  let notCreatedSelfOk :=
    match exec 40 progToSelf .none (.Ok shBase ∅) with
    | .error (.YulHalt (.Ok after _) _) =>
      slot0 after == ⟨0⟩ &&
      !after.substate.selfDestructSet.contains selfAddr &&
      after.substate.accessedAccounts.contains selfAddr &&
      balOf after selfAddr == ⟨1000⟩
    | _ => false
  let shCreated := { shBase with createdAccounts := shBase.createdAccounts.insert selfAddr }
  let createdOtherOk :=
    match exec 40 progToOther .none (.Ok shCreated ∅) with
    | .error (.YulHalt (.Ok after _) _) =>
      slot0 after == ⟨0⟩ &&
      after.substate.selfDestructSet.contains selfAddr &&
      after.substate.accessedAccounts.contains benAddr &&
      balOf after selfAddr == ⟨0⟩ &&
      balOf after benAddr == ⟨1250⟩
    | _ => false
  let createdSelfOk :=
    match exec 40 progToSelf .none (.Ok shCreated ∅) with
    | .error (.YulHalt (.Ok after _) _) =>
      slot0 after == ⟨0⟩ &&
      after.substate.selfDestructSet.contains selfAddr &&
      after.substate.accessedAccounts.contains selfAddr &&
      balOf after selfAddr == ⟨0⟩
    | _ => false
  notCreatedOtherOk && notCreatedSelfOk && createdOtherOk && createdSelfOk

/-- Yul `staticcall` executes pure precompiles `0x04` (`identity`) and `0x05` (`expmod`, with the
EIP-7823 1024-byte length cap) and fails closed on opaque precompiles such as `0x01` (`ecrecover`). -/
def precompileStaticCallTest : Bool :=
  let base := stateEg₁.toSharedState
  let idParent := { base with memory := ⟨#[10, 20, 30, 40]⟩ }
  let idArgs := callArgs .STATICCALL ⟨4⟩ ⟨0⟩ ⟨0⟩ ⟨4⟩ ⟨64⟩ ⟨4⟩
  let identityOk :=
    match primCall 40 (.Ok idParent ∅) .STATICCALL idArgs with
    | .ok (.Ok after _, [status]) =>
      status == ⟨1⟩ &&
      after.returnData.data == #[10, 20, 30, 40] &&
      (after.memory.readWithoutPadding 64 4).data == #[10, 20, 30, 40] &&
      after.substate.accessedAccounts.contains (AccountAddress.ofNat 4)
    | _ => false
  let expInput : ByteArray :=
    (⟨1⟩ : UInt256).toByteArray ++
    (⟨1⟩ : UInt256).toByteArray ++
    (⟨1⟩ : UInt256).toByteArray ++
    ⟨#[3, 4, 5]⟩
  let expParent := { base with memory := expInput }
  let expArgs := callArgs .STATICCALL ⟨5⟩ ⟨0⟩ ⟨0⟩ (.ofNat expInput.size) ⟨128⟩ ⟨1⟩
  let expmodOk :=
    match primCall 40 (.Ok expParent ∅) .STATICCALL expArgs with
    | .ok (.Ok after _, [status]) =>
      status == ⟨1⟩ &&
      after.returnData.data == #[1] &&
      (after.memory.readWithoutPadding 128 1).data == #[1] &&
      after.substate.accessedAccounts.contains (AccountAddress.ofNat 5)
    | _ => false
  let bigInput : ByteArray :=
    (⟨1025⟩ : UInt256).toByteArray ++
    (⟨1⟩ : UInt256).toByteArray ++
    (⟨1⟩ : UInt256).toByteArray
  let bigParent := { base with memory := bigInput, returnData := ⟨#[77]⟩ }
  let bigArgs := callArgs .STATICCALL ⟨5⟩ ⟨0⟩ ⟨0⟩ (.ofNat bigInput.size) ⟨128⟩ ⟨1⟩
  let expmodTooBigOk :=
    match primCall 40 (.Ok bigParent ∅) .STATICCALL bigArgs with
    | .ok (.Ok after _, [status]) =>
      status == ⟨0⟩ &&
      after.returnData.data == #[] &&
      after.substate.accessedAccounts.contains (AccountAddress.ofNat 5)
    | _ => false
  let ecArgs := callArgs .STATICCALL ⟨1⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩
  let ecrecoverFailClosed :=
    match primCall 40 (.Ok base ∅) .STATICCALL ecArgs with
    | .error .InvalidInstruction => true
    | _ => false
  identityOk && expmodOk && expmodTooBigOk && ecrecoverFailClosed

#guard WellScoped (<s { { let x := 1 } { let x := 2 } } >)
#guard ¬ WellScoped (<s { let x := 1 { let x := 2 } } >)
#guard ¬ WellScoped (<s { x := 1 } >)
#guard ¬ WellScoped (<s { for { } 1 { break } { } } >)
#guard WellScoped (<s { let i := 0 for { } lt(i, 3) { i := add(i, 1) } { if eq(i, 1) { continue } break } } >)
#guard ¬ WellScoped (<s { leave } >)
#guard (<f function okLeave(x) -> r { r := x leave } >).WellScoped
#guard WellScoped (<s { let acc := 0 for { let i := 0 } lt(i, 5) { i := add(i, 1) } { acc := add(acc, i) } let i := 5 acc := add(acc, i) } >)
#guard ¬ WellScoped (<s { let i := 0 for { let i := 1 } lt(i, 5) { i := add(i, 1) } { } } >)
#guard ¬ WellScoped (<s { for { } 1 { } { for { break } 1 { } { } } } >)
#guard ¬ WellScoped (<s { for { } 1 { } { for { continue } 1 { } { } } } >)
#guard (<f function okInitLeave() -> r { for { r := 7 leave } 1 { } { } } >).WellScoped
#guard ¬ WellScoped (<s { for { leave } 1 { } { } } >)
-- `checkStmt` accepts `break` in the body of a loop that sits inside an initializer.
#guard WellScoped (<s { for { for { } 1 { } { break } } 0 { } { } } >)
-- `checkStmt` rejects a body that declares the variable of the initializer again.
#guard ¬ WellScoped (<s { for { let i := 0 } lt(i, 5) { i := add(i, 1) } { let i := 1 } } >)
-- Every function of the solc output is well scoped.
#guard solcSumFromFunctions.all fun (_, f) => decide f.WellScoped

/-- `execStrict` runs `stmt` from the store `acc = 0` to a store with `acc = expected` and without
`i`. With `leaves`, the run must end in a `leave`; without it, in a state `.Ok`. -/
private def strictLoopEndsWith (leaves : Bool) (expected : Nat) (stmt : Stmt) : Bool :=
  let store : VarStore := (∅ : VarStore).insert "acc" (UInt256.ofNat 0)
  let finalStore : Option VarStore :=
    match execStrict 40 stmt .none (.Ok Inhabited.default store), leaves with
    | .ok (.Ok _ st), false => some st
    | .ok (.Checkpoint (.Leave _ st)), true => some st
    | _, _ => none
  match finalStore with
  | some st => st.get? "acc" == some (UInt256.ofNat expected) && st.get? "i" == none
  | none => false

-- `execStrict` removes the variable of the initializer when the loop ends normally, by `break`,
-- and by `leave`.
#guard strictLoopEndsWith false 6
  (<s for { let i := 0 } lt(i, 4) { i := add(i, 1) } { acc := add(acc, i) } >)
#guard strictLoopEndsWith false 3
  (<s for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, 3) { break } acc := add(acc, i) } >)
#guard strictLoopEndsWith true 3
  (<s for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, 3) { leave } acc := add(acc, i) } >)

end Yul

end EvmYul

open EvmYul.Yul

-- Run this test via `lake exe yulSemanticsTests`; it exits with status 1 if any check fails.

/-- Print `name: actual -- Success|Failure` and return whether `actual = expected`. -/
def check (name actual expected : String) : IO Bool := do
  let ok := actual = expected
  IO.println s!"{name}: {actual} -- {if ok then "Success" else "Failure"}"
  return ok

def main : IO UInt32 := do
  let mut results : Array Bool := #[]
  for action in [
    check "test₁" s!"{test₁}" "[101 [(0, 42)], 102 [(0, 42)], 103 [], 104 []]",
    check "test₂" s!"{test₂}" "[101 [], 102 [(0, 21)], 103 [(0, 21)], 104 []]",
    check "test₃" s!"{test₃}" "Revert",
    check "test₄" s!"{test₄}" "[101 [], 102 [(0, 5)], 103 [], 104 []]",
    check "test₅" s!"{test₅}" "[101 [], 102 [(0, 5)], 103 [], 104 []]",
    check "test₆" s!"{test₆}" "InvalidMemoryAccess",
    check "test₇" s!"{test₇}" "ok",
    check "test₈" s!"{test₈}" "Revert [0, 0, 0, 0]",
    check "test₉" s!"{test₉}" "[1, 2, 3] [1, 2] [0]",
    check "test₁₀" s!"{test₁₀}" "[] 0 [0]"
  ] do
    results := results.push (← action)
  for op in allCallOps do
    for reverts in [false, true] do
      results := results.push (← check s!"{callOpName op} call frame (reverts={reverts})"
        (toString (callFrameTest op reverts)) "true")
  for (name, ok) in [
    ("callOutputSliceTest", callOutputSliceTest),
    ("callEarlyReturnTest", callEarlyReturnTest),
    ("callChildOobReturnDataCopyTest", callChildOobReturnDataCopyTest),
    ("callcodeStaticValueTest", callcodeStaticValueTest),
    ("callZeroValueAndTransferTest", callZeroValueAndTransferTest),
    ("callExtraArgsRejectedTest", callExtraArgsRejectedTest),
    ("lookupMemoryHighActiveWordsTest", lookupMemoryHighActiveWordsTest),
    ("leaveUnassignedReturnTest", leaveUnassignedReturnTest),
    ("forLoopControlFlowTest", forLoopControlFlowTest),
    ("forLoopInitTest", forLoopInitTest),
    ("forLoopSolcOutputTest", forLoopSolcOutputTest),
    ("defaultlessSwitchFallthroughTest", defaultlessSwitchFallthroughTest),
    ("selfdestructEip6780Test", selfdestructEip6780Test),
    ("precompileStaticCallTest", precompileStaticCallTest)
  ] do
    results := results.push (← check name (toString ok) "true")
  let failures := results.foldl (fun n ok => if ok then n else n + 1) 0
  IO.println s!"{results.size - failures}/{results.size} checks passed"
  return if failures = 0 then 0 else 1
