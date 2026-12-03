// Lean compiler output
// Module: KO
// Imports: public import Init public meta import Init
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
lean_object* l_String_Slice_slice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_String_splitOnAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_toNat_x21(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* l_IO_FS_Stream_putStrLn(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* lean_get_stdin();
lean_object* lean_get_stdout();
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_term_u2115___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "termℕ"};
static const lean_object* l_term_u2115___closed__0 = (const lean_object*)&l_term_u2115___closed__0_value;
static const lean_ctor_object l_term_u2115___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_term_u2115___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 70, 148, 59, 158, 17, 147, 87)}};
static const lean_object* l_term_u2115___closed__1 = (const lean_object*)&l_term_u2115___closed__1_value;
static const lean_string_object l_term_u2115___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "ℕ"};
static const lean_object* l_term_u2115___closed__2 = (const lean_object*)&l_term_u2115___closed__2_value;
static const lean_ctor_object l_term_u2115___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_term_u2115___closed__2_value)}};
static const lean_object* l_term_u2115___closed__3 = (const lean_object*)&l_term_u2115___closed__3_value;
static const lean_ctor_object l_term_u2115___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_term_u2115___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_term_u2115___closed__3_value)}};
static const lean_object* l_term_u2115___closed__4 = (const lean_object*)&l_term_u2115___closed__4_value;
LEAN_EXPORT const lean_object* l_term_u2115 = (const lean_object*)&l_term_u2115___closed__4_value;
static const lean_string_object l___aux__KO______macroRules__term_u2115__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___aux__KO______macroRules__term_u2115__1___closed__0 = (const lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__0_value;
static lean_once_cell_t l___aux__KO______macroRules__term_u2115__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___aux__KO______macroRules__term_u2115__1___closed__1;
static const lean_ctor_object l___aux__KO______macroRules__term_u2115__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___aux__KO______macroRules__term_u2115__1___closed__2 = (const lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__2_value;
static const lean_ctor_object l___aux__KO______macroRules__term_u2115__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__KO______macroRules__term_u2115__1___closed__3 = (const lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__3_value;
static const lean_ctor_object l___aux__KO______macroRules__term_u2115__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__2_value)}};
static const lean_object* l___aux__KO______macroRules__term_u2115__1___closed__4 = (const lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__4_value;
static const lean_ctor_object l___aux__KO______macroRules__term_u2115__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___aux__KO______macroRules__term_u2115__1___closed__5 = (const lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__5_value;
static const lean_ctor_object l___aux__KO______macroRules__term_u2115__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__3_value),((lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__5_value)}};
static const lean_object* l___aux__KO______macroRules__term_u2115__1___closed__6 = (const lean_object*)&l___aux__KO______macroRules__term_u2115__1___closed__6_value;
LEAN_EXPORT lean_object* l___aux__KO______macroRules__term_u2115__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___aux__KO______macroRules__term_u2115__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___aux__KO______unexpand__Nat__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l___aux__KO______unexpand__Nat__1___closed__0 = (const lean_object*)&l___aux__KO______unexpand__Nat__1___closed__0_value;
static const lean_ctor_object l___aux__KO______unexpand__Nat__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___aux__KO______unexpand__Nat__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l___aux__KO______unexpand__Nat__1___closed__1 = (const lean_object*)&l___aux__KO______unexpand__Nat__1___closed__1_value;
LEAN_EXPORT lean_object* l___aux__KO______unexpand__Nat__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___aux__KO______unexpand__Nat__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_lrec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_lrec___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_lrec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_lrec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_nrecR___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_nrecR___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_nrecR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_nrecR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_nP;
static lean_once_cell_t l_fullM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_fullM___closed__0;
LEAN_EXPORT lean_object* l_fullM;
static lean_once_cell_t l_hiM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_hiM___closed__0;
LEAN_EXPORT lean_object* l_hiM;
static lean_once_cell_t l_allM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_allM___closed__0;
static lean_once_cell_t l_allM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_allM___closed__1;
LEAN_EXPORT lean_object* l_allM;
LEAN_EXPORT lean_object* l_sp(lean_object*);
LEAN_EXPORT lean_object* l_sp___boxed(lean_object*);
LEAN_EXPORT lean_object* l_cutN___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_cutN___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_cutN___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_cutN___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_cutN___closed__0 = (const lean_object*)&l_cutN___closed__0_value;
LEAN_EXPORT lean_object* l_cutN(lean_object*);
LEAN_EXPORT uint8_t l_memN___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_memN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_memN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_memN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_app___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_app___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_app___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_app___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_app___closed__0 = (const lean_object*)&l_app___closed__0_value;
LEAN_EXPORT lean_object* l_app(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_app___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_isGoal___lam__0(uint8_t, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_isGoal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_isGoal___lam__1(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_isGoal___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_isGoal___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_isGoal___lam__0___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_isGoal___closed__0 = (const lean_object*)&l_isGoal___closed__0_value;
static const lean_closure_object l_isGoal___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_isGoal___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_isGoal___closed__0_value)} };
static const lean_object* l_isGoal___closed__1 = (const lean_object*)&l_isGoal___closed__1_value;
LEAN_EXPORT uint8_t l_isGoal(lean_object*);
LEAN_EXPORT lean_object* l_isGoal___boxed(lean_object*);
LEAN_EXPORT uint8_t l_anyK___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_anyK___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_anyK(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_anyK___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_hdK___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_hdK___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_hdK___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_hdK___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_hdK___closed__0 = (const lean_object*)&l_hdK___closed__0_value;
static const lean_ctor_object l_hdK___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_hdK___closed__1 = (const lean_object*)&l_hdK___closed__1_value;
LEAN_EXPORT lean_object* l_hdK(lean_object*);
LEAN_EXPORT lean_object* l_dz(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_dz___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keep2___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keep2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keep2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keep2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keepB(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keepB___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keepA(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keepA___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_keeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_cand0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_cand0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_cand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_cand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_opsN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_opsN___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_pairKS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_pairKS___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_forceN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_revK___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_revK___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_revK___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_revK___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_revK___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_revK___closed__0 = (const lean_object*)&l_revK___closed__0_value;
LEAN_EXPORT lean_object* l_revK(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_insK___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_insK___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_insK(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_mkR___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_mkR___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_mkR___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_mkR(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_mkR___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_sortK___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_sortK___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_sortK___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_sortK___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_sortK___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_sortK___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_sortK___closed__0 = (const lean_object*)&l_sortK___closed__0_value;
static const lean_closure_object l_sortK___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_sortK___lam__2___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_sortK___closed__1 = (const lean_object*)&l_sortK___closed__1_value;
LEAN_EXPORT lean_object* l_sortK(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_canonMap___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_canonMap___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_canonMap___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_canonMap___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_canonMap___lam__2___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_canonMap___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_canonMap___lam__2___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_canonMap___closed__0 = (const lean_object*)&l_canonMap___closed__0_value;
LEAN_EXPORT lean_object* l_canonMap(lean_object*);
LEAN_EXPORT lean_object* l_prodN___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_prodN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_prodN(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_candZ(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_candZ___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_pairZ(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_pairZ___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_pairK(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_pairK___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_flt0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_flt0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_fltT___redArg();
LEAN_EXPORT lean_object* l_fltT___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_fltT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_fltT___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_innerK___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_innerK___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_innerK___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_innerK___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_innerK___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_innerK___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_innerK___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_innerK___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_innerK___closed__0 = (const lean_object*)&l_innerK___closed__0_value;
LEAN_EXPORT lean_object* l_innerK(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_outerK___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_outerK(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kidsG(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_kids___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kids___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kids___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kids___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_kids___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_flt0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_kids___lam__2___closed__0 = (const lean_object*)&l_kids___lam__2___closed__0_value;
LEAN_EXPORT lean_object* l_kids___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kids___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_kids___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_kids___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_kids___closed__0 = (const lean_object*)&l_kids___closed__0_value;
LEAN_EXPORT lean_object* l_kids(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kidsRoot___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kidsRoot___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kidsRoot(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_crossC___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_crossC___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_crossC___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_crossC___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_crossC___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_crossC___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_crossC___closed__0 = (const lean_object*)&l_crossC___closed__0_value;
static const lean_closure_object l_crossC___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_crossC___lam__1___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_crossC___closed__1 = (const lean_object*)&l_crossC___closed__1_value;
LEAN_EXPORT uint8_t l_crossC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_crossC___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_collOK___lam__0(lean_object*, uint8_t, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_collOK___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_collOK(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_collOK___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_node___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_node___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_node___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_node___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_node___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_node___lam__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_node___closed__0 = (const lean_object*)&l_node___closed__0_value;
LEAN_EXPORT uint8_t l_node(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_node___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_root(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_root___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_cutFull(lean_object*);
LEAN_EXPORT lean_object* l_cutFull___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00subl_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_subl(lean_object*);
LEAN_EXPORT lean_object* l_kidsOf(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kidsOf___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00readNats_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__0 = (const lean_object*)&l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__0_value;
static const lean_string_object l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__1 = (const lean_object*)&l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__2 = (const lean_object*)&l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__3;
static lean_once_cell_t l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__4;
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00readNats_spec__0(lean_object*, lean_object*);
static const lean_string_object l_readNats___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_readNats___closed__0 = (const lean_object*)&l_readNats___closed__0_value;
LEAN_EXPORT lean_object* l_readNats(lean_object*);
LEAN_EXPORT lean_object* l_readNats___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "K "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00main_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00main_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00main_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00main_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "kids "};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_string_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " cut "};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
static const lean_string_object l_main___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " goal "};
static const lean_object* l_main___closed__2 = (const lean_object*)&l_main___closed__2_value;
static const lean_string_object l_main___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "onlyfull "};
static const lean_object* l_main___closed__3 = (const lean_object*)&l_main___closed__3_value;
LEAN_EXPORT lean_object* _lean_main();
LEAN_EXPORT lean_object* l_main___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___aux__KO______macroRules__term_u2115__1___closed__1(void){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_13_ = ((lean_object*)(l___aux__KO______macroRules__term_u2115__1___closed__0));
v___x_14_ = l_String_toRawSubstring_x27(v___x_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l___aux__KO______macroRules__term_u2115__1(lean_object* v_x_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v___x_31_; uint8_t v___x_32_; 
v___x_31_ = ((lean_object*)(l_term_u2115___closed__1));
v___x_32_ = l_Lean_Syntax_isOfKind(v_x_28_, v___x_31_);
if (v___x_32_ == 0)
{
lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_33_ = lean_box(1);
v___x_34_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_34_, 0, v___x_33_);
lean_ctor_set(v___x_34_, 1, v_a_30_);
return v___x_34_;
}
else
{
lean_object* v_quotContext_35_; lean_object* v_currMacroScope_36_; lean_object* v_ref_37_; uint8_t v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v_quotContext_35_ = lean_ctor_get(v_a_29_, 1);
v_currMacroScope_36_ = lean_ctor_get(v_a_29_, 2);
v_ref_37_ = lean_ctor_get(v_a_29_, 5);
v___x_38_ = 0;
v___x_39_ = l_Lean_SourceInfo_fromRef(v_ref_37_, v___x_38_);
v___x_40_ = lean_obj_once(&l___aux__KO______macroRules__term_u2115__1___closed__1, &l___aux__KO______macroRules__term_u2115__1___closed__1_once, _init_l___aux__KO______macroRules__term_u2115__1___closed__1);
v___x_41_ = ((lean_object*)(l___aux__KO______macroRules__term_u2115__1___closed__2));
lean_inc(v_currMacroScope_36_);
lean_inc(v_quotContext_35_);
v___x_42_ = l_Lean_addMacroScope(v_quotContext_35_, v___x_41_, v_currMacroScope_36_);
v___x_43_ = ((lean_object*)(l___aux__KO______macroRules__term_u2115__1___closed__6));
v___x_44_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_44_, 0, v___x_39_);
lean_ctor_set(v___x_44_, 1, v___x_40_);
lean_ctor_set(v___x_44_, 2, v___x_42_);
lean_ctor_set(v___x_44_, 3, v___x_43_);
v___x_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
lean_ctor_set(v___x_45_, 1, v_a_30_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* l___aux__KO______macroRules__term_u2115__1___boxed(lean_object* v_x_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
v_res_49_ = l___aux__KO______macroRules__term_u2115__1(v_x_46_, v_a_47_, v_a_48_);
lean_dec_ref(v_a_47_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___aux__KO______unexpand__Nat__1(lean_object* v_x_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
lean_object* v___x_56_; uint8_t v___x_57_; 
v___x_56_ = ((lean_object*)(l___aux__KO______unexpand__Nat__1___closed__1));
lean_inc(v_x_53_);
v___x_57_ = l_Lean_Syntax_isOfKind(v_x_53_, v___x_56_);
if (v___x_57_ == 0)
{
lean_object* v___x_58_; lean_object* v___x_59_; 
lean_dec(v_x_53_);
v___x_58_ = lean_box(0);
v___x_59_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
lean_ctor_set(v___x_59_, 1, v_a_55_);
return v___x_59_;
}
else
{
lean_object* v_ref_60_; uint8_t v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v_ref_60_ = l_Lean_replaceRef(v_x_53_, v_a_54_);
lean_dec(v_x_53_);
v___x_61_ = 0;
v___x_62_ = l_Lean_SourceInfo_fromRef(v_ref_60_, v___x_61_);
lean_dec(v_ref_60_);
v___x_63_ = ((lean_object*)(l_term_u2115___closed__1));
v___x_64_ = ((lean_object*)(l_term_u2115___closed__2));
lean_inc(v___x_62_);
v___x_65_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_65_, 0, v___x_62_);
lean_ctor_set(v___x_65_, 1, v___x_64_);
v___x_66_ = l_Lean_Syntax_node1(v___x_62_, v___x_63_, v___x_65_);
v___x_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v_a_55_);
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* l___aux__KO______unexpand__Nat__1___boxed(lean_object* v_x_68_, lean_object* v_a_69_, lean_object* v_a_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l___aux__KO______unexpand__Nat__1(v_x_68_, v_a_69_, v_a_70_);
lean_dec(v_a_69_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l_lrec___redArg(lean_object* v_n_72_, lean_object* v_c_73_, lean_object* v_x_74_){
_start:
{
if (lean_obj_tag(v_x_74_) == 0)
{
lean_dec(v_c_73_);
lean_inc(v_n_72_);
return v_n_72_;
}
else
{
lean_object* v_head_75_; lean_object* v_tail_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v_head_75_ = lean_ctor_get(v_x_74_, 0);
lean_inc(v_head_75_);
v_tail_76_ = lean_ctor_get(v_x_74_, 1);
lean_inc_n(v_tail_76_, 2);
lean_dec_ref_known(v_x_74_, 2);
lean_inc(v_c_73_);
v___x_77_ = l_lrec___redArg(v_n_72_, v_c_73_, v_tail_76_);
v___x_78_ = lean_apply_3(v_c_73_, v_head_75_, v_tail_76_, v___x_77_);
return v___x_78_;
}
}
}
LEAN_EXPORT lean_object* l_lrec___redArg___boxed(lean_object* v_n_79_, lean_object* v_c_80_, lean_object* v_x_81_){
_start:
{
lean_object* v_res_82_; 
v_res_82_ = l_lrec___redArg(v_n_79_, v_c_80_, v_x_81_);
lean_dec(v_n_79_);
return v_res_82_;
}
}
LEAN_EXPORT lean_object* l_lrec(lean_object* v_00_u03b1_83_, lean_object* v_00_u03b2_84_, lean_object* v_n_85_, lean_object* v_c_86_, lean_object* v_x_87_){
_start:
{
lean_object* v___x_88_; 
v___x_88_ = l_lrec___redArg(v_n_85_, v_c_86_, v_x_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_lrec___boxed(lean_object* v_00_u03b1_89_, lean_object* v_00_u03b2_90_, lean_object* v_n_91_, lean_object* v_c_92_, lean_object* v_x_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_lrec(v_00_u03b1_89_, v_00_u03b2_90_, v_n_91_, v_c_92_, v_x_93_);
lean_dec(v_n_91_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_nrecR___redArg(lean_object* v_z_95_, lean_object* v_s_96_, lean_object* v_x_97_){
_start:
{
lean_object* v_zero_98_; uint8_t v_isZero_99_; 
v_zero_98_ = lean_unsigned_to_nat(0u);
v_isZero_99_ = lean_nat_dec_eq(v_x_97_, v_zero_98_);
if (v_isZero_99_ == 1)
{
lean_dec(v_s_96_);
lean_inc(v_z_95_);
return v_z_95_;
}
else
{
lean_object* v_one_100_; lean_object* v_n_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v_one_100_ = lean_unsigned_to_nat(1u);
v_n_101_ = lean_nat_sub(v_x_97_, v_one_100_);
lean_inc(v_s_96_);
v___x_102_ = l_nrecR___redArg(v_z_95_, v_s_96_, v_n_101_);
v___x_103_ = lean_apply_2(v_s_96_, v_n_101_, v___x_102_);
return v___x_103_;
}
}
}
LEAN_EXPORT lean_object* l_nrecR___redArg___boxed(lean_object* v_z_104_, lean_object* v_s_105_, lean_object* v_x_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_nrecR___redArg(v_z_104_, v_s_105_, v_x_106_);
lean_dec(v_x_106_);
lean_dec(v_z_104_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_nrecR(lean_object* v_00_u03b2_108_, lean_object* v_z_109_, lean_object* v_s_110_, lean_object* v_x_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_nrecR___redArg(v_z_109_, v_s_110_, v_x_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_nrecR___boxed(lean_object* v_00_u03b2_113_, lean_object* v_z_114_, lean_object* v_s_115_, lean_object* v_x_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_nrecR(v_00_u03b2_113_, v_z_114_, v_s_115_, v_x_116_);
lean_dec(v_x_116_);
lean_dec(v_z_114_);
return v_res_117_;
}
}
static lean_object* _init_l_nP(void){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = lean_unsigned_to_nat(128u);
return v___x_118_;
}
}
static lean_object* _init_l_fullM___closed__0(void){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = lean_cstr_to_nat("340282366920938463463374607431768211455");
return v___x_119_;
}
}
static lean_object* _init_l_fullM(void){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = lean_obj_once(&l_fullM___closed__0, &l_fullM___closed__0_once, _init_l_fullM___closed__0);
return v___x_120_;
}
}
static lean_object* _init_l_hiM___closed__0(void){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = lean_cstr_to_nat("115792089237316195423570985008687907852929702298719625575994209400481361428480");
return v___x_121_;
}
}
static lean_object* _init_l_hiM(void){
_start:
{
lean_object* v___x_122_; 
v___x_122_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
return v___x_122_;
}
}
static lean_object* _init_l_allM___closed__0(void){
_start:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(256u);
v___x_124_ = lean_unsigned_to_nat(2u);
v___x_125_ = lean_nat_pow(v___x_124_, v___x_123_);
return v___x_125_;
}
}
static lean_object* _init_l_allM___closed__1(void){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_obj_once(&l_allM___closed__0, &l_allM___closed__0_once, _init_l_allM___closed__0);
v___x_128_ = lean_nat_sub(v___x_127_, v___x_126_);
return v___x_128_;
}
}
static lean_object* _init_l_allM(void){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = lean_obj_once(&l_allM___closed__1, &l_allM___closed__1_once, _init_l_allM___closed__1);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_sp(lean_object* v_x_130_){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = lean_unsigned_to_nat(128u);
v___x_132_ = lean_nat_shiftr(v_x_130_, v___x_131_);
v___x_133_ = lean_nat_lxor(v___x_132_, v_x_130_);
lean_dec(v___x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_sp___boxed(lean_object* v_x_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_sp(v_x_134_);
lean_dec(v_x_134_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l_cutN___lam__0(lean_object* v_w_136_, lean_object* v_x_137_, lean_object* v_ih_138_){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_139_ = lean_unsigned_to_nat(128u);
v___x_140_ = lean_nat_shiftr(v_w_136_, v___x_139_);
v___x_141_ = lean_nat_lxor(v___x_140_, v_w_136_);
lean_dec(v___x_140_);
v___x_142_ = lean_nat_lor(v___x_141_, v_ih_138_);
lean_dec(v___x_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_cutN___lam__0___boxed(lean_object* v_w_143_, lean_object* v_x_144_, lean_object* v_ih_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_cutN___lam__0(v_w_143_, v_x_144_, v_ih_145_);
lean_dec(v_ih_145_);
lean_dec(v_x_144_);
lean_dec(v_w_143_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l_cutN(lean_object* v_l_148_){
_start:
{
lean_object* v___f_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___f_149_ = ((lean_object*)(l_cutN___closed__0));
v___x_150_ = lean_unsigned_to_nat(0u);
v___x_151_ = l_lrec___redArg(v___x_150_, v___f_149_, v_l_148_);
return v___x_151_;
}
}
LEAN_EXPORT uint8_t l_memN___lam__0(lean_object* v_z_152_, lean_object* v_w_153_, lean_object* v_x_154_, uint8_t v_ih_155_){
_start:
{
uint8_t v___x_156_; 
v___x_156_ = lean_nat_dec_eq(v_z_152_, v_w_153_);
if (v___x_156_ == 0)
{
return v_ih_155_;
}
else
{
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* l_memN___lam__0___boxed(lean_object* v_z_157_, lean_object* v_w_158_, lean_object* v_x_159_, lean_object* v_ih_160_){
_start:
{
uint8_t v_ih_boxed_161_; uint8_t v_res_162_; lean_object* v_r_163_; 
v_ih_boxed_161_ = lean_unbox(v_ih_160_);
v_res_162_ = l_memN___lam__0(v_z_157_, v_w_158_, v_x_159_, v_ih_boxed_161_);
lean_dec(v_x_159_);
lean_dec(v_w_158_);
lean_dec(v_z_157_);
v_r_163_ = lean_box(v_res_162_);
return v_r_163_;
}
}
LEAN_EXPORT uint8_t l_memN(lean_object* v_z_164_, lean_object* v_l_165_){
_start:
{
lean_object* v___f_166_; uint8_t v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___f_166_ = lean_alloc_closure((void*)(l_memN___lam__0___boxed), 4, 1);
lean_closure_set(v___f_166_, 0, v_z_164_);
v___x_167_ = 0;
v___x_168_ = lean_box(v___x_167_);
v___x_169_ = l_lrec___redArg(v___x_168_, v___f_166_, v_l_165_);
lean_dec(v___x_168_);
v___x_170_ = lean_unbox(v___x_169_);
lean_dec(v___x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_memN___boxed(lean_object* v_z_171_, lean_object* v_l_172_){
_start:
{
uint8_t v_res_173_; lean_object* v_r_174_; 
v_res_173_ = l_memN(v_z_171_, v_l_172_);
v_r_174_ = lean_box(v_res_173_);
return v_r_174_;
}
}
LEAN_EXPORT lean_object* l_app___lam__0(lean_object* v_w_175_, lean_object* v_x_176_, lean_object* v_ih_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_178_, 0, v_w_175_);
lean_ctor_set(v___x_178_, 1, v_ih_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_app___lam__0___boxed(lean_object* v_w_179_, lean_object* v_x_180_, lean_object* v_ih_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_app___lam__0(v_w_179_, v_x_180_, v_ih_181_);
lean_dec(v_x_180_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* l_app(lean_object* v_l_184_, lean_object* v_r_185_){
_start:
{
lean_object* v___f_186_; lean_object* v___x_187_; 
v___f_186_ = ((lean_object*)(l_app___closed__0));
v___x_187_ = l_lrec___redArg(v_r_185_, v___f_186_, v_l_184_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_app___boxed(lean_object* v_l_188_, lean_object* v_r_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_app(v_l_188_, v_r_189_);
lean_dec(v_r_189_);
return v_res_190_;
}
}
LEAN_EXPORT uint8_t l_isGoal___lam__0(uint8_t v___x_191_, lean_object* v_x_192_, lean_object* v_x_193_, uint8_t v_x_194_){
_start:
{
return v___x_191_;
}
}
LEAN_EXPORT lean_object* l_isGoal___lam__0___boxed(lean_object* v___x_195_, lean_object* v_x_196_, lean_object* v_x_197_, lean_object* v_x_198_){
_start:
{
uint8_t v___x_58__boxed_199_; uint8_t v_x_61__boxed_200_; uint8_t v_res_201_; lean_object* v_r_202_; 
v___x_58__boxed_199_ = lean_unbox(v___x_195_);
v_x_61__boxed_200_ = lean_unbox(v_x_198_);
v_res_201_ = l_isGoal___lam__0(v___x_58__boxed_199_, v_x_196_, v_x_197_, v_x_61__boxed_200_);
lean_dec(v_x_197_);
lean_dec(v_x_196_);
v_r_202_ = lean_box(v_res_201_);
return v_r_202_;
}
}
LEAN_EXPORT uint8_t l_isGoal___lam__1(lean_object* v___f_203_, lean_object* v_w_204_, lean_object* v_t_205_, uint8_t v_x_206_){
_start:
{
lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_207_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
v___x_208_ = lean_nat_dec_eq(v_w_204_, v___x_207_);
if (v___x_208_ == 0)
{
lean_object* v___x_209_; uint8_t v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_209_ = lean_obj_once(&l_fullM___closed__0, &l_fullM___closed__0_once, _init_l_fullM___closed__0);
v___x_210_ = lean_nat_dec_eq(v_w_204_, v___x_209_);
v___x_211_ = lean_box(v___x_210_);
v___x_212_ = l_lrec___redArg(v___x_211_, v___f_203_, v_t_205_);
lean_dec(v___x_211_);
v___x_213_ = lean_unbox(v___x_212_);
lean_dec(v___x_212_);
return v___x_213_;
}
else
{
lean_object* v___x_214_; lean_object* v___x_215_; uint8_t v___x_216_; 
v___x_214_ = lean_box(v___x_208_);
v___x_215_ = l_lrec___redArg(v___x_214_, v___f_203_, v_t_205_);
lean_dec(v___x_214_);
v___x_216_ = lean_unbox(v___x_215_);
lean_dec(v___x_215_);
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l_isGoal___lam__1___boxed(lean_object* v___f_217_, lean_object* v_w_218_, lean_object* v_t_219_, lean_object* v_x_220_){
_start:
{
uint8_t v_x_73__boxed_221_; uint8_t v_res_222_; lean_object* v_r_223_; 
v_x_73__boxed_221_ = lean_unbox(v_x_220_);
v_res_222_ = l_isGoal___lam__1(v___f_217_, v_w_218_, v_t_219_, v_x_73__boxed_221_);
lean_dec(v_w_218_);
v_r_223_ = lean_box(v_res_222_);
return v_r_223_;
}
}
LEAN_EXPORT uint8_t l_isGoal(lean_object* v_ws_229_){
_start:
{
uint8_t v___x_230_; lean_object* v___f_231_; lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_230_ = 0;
v___f_231_ = ((lean_object*)(l_isGoal___closed__1));
v___x_232_ = lean_box(v___x_230_);
v___x_233_ = l_lrec___redArg(v___x_232_, v___f_231_, v_ws_229_);
lean_dec(v___x_232_);
v___x_234_ = lean_unbox(v___x_233_);
lean_dec(v___x_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_isGoal___boxed(lean_object* v_ws_235_){
_start:
{
uint8_t v_res_236_; lean_object* v_r_237_; 
v_res_236_ = l_isGoal(v_ws_235_);
v_r_237_ = lean_box(v_res_236_);
return v_r_237_;
}
}
LEAN_EXPORT uint8_t l_anyK___lam__0(lean_object* v_f_238_, lean_object* v_c_239_, lean_object* v_x_240_, uint8_t v_ih_241_){
_start:
{
lean_object* v_fst_242_; lean_object* v_snd_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v_fst_242_ = lean_ctor_get(v_c_239_, 0);
lean_inc(v_fst_242_);
v_snd_243_ = lean_ctor_get(v_c_239_, 1);
lean_inc(v_snd_243_);
lean_dec_ref(v_c_239_);
v___x_244_ = lean_apply_2(v_f_238_, v_fst_242_, v_snd_243_);
v___x_245_ = lean_unbox(v___x_244_);
if (v___x_245_ == 0)
{
return v_ih_241_;
}
else
{
uint8_t v___x_246_; 
v___x_246_ = lean_unbox(v___x_244_);
return v___x_246_;
}
}
}
LEAN_EXPORT lean_object* l_anyK___lam__0___boxed(lean_object* v_f_247_, lean_object* v_c_248_, lean_object* v_x_249_, lean_object* v_ih_250_){
_start:
{
uint8_t v_ih_boxed_251_; uint8_t v_res_252_; lean_object* v_r_253_; 
v_ih_boxed_251_ = lean_unbox(v_ih_250_);
v_res_252_ = l_anyK___lam__0(v_f_247_, v_c_248_, v_x_249_, v_ih_boxed_251_);
lean_dec(v_x_249_);
v_r_253_ = lean_box(v_res_252_);
return v_r_253_;
}
}
LEAN_EXPORT uint8_t l_anyK(lean_object* v_f_254_, lean_object* v_l_255_){
_start:
{
lean_object* v___f_256_; uint8_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; uint8_t v___x_260_; 
v___f_256_ = lean_alloc_closure((void*)(l_anyK___lam__0___boxed), 4, 1);
lean_closure_set(v___f_256_, 0, v_f_254_);
v___x_257_ = 0;
v___x_258_ = lean_box(v___x_257_);
v___x_259_ = l_lrec___redArg(v___x_258_, v___f_256_, v_l_255_);
lean_dec(v___x_258_);
v___x_260_ = lean_unbox(v___x_259_);
lean_dec(v___x_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_anyK___boxed(lean_object* v_f_261_, lean_object* v_l_262_){
_start:
{
uint8_t v_res_263_; lean_object* v_r_264_; 
v_res_263_ = l_anyK(v_f_261_, v_l_262_);
v_r_264_ = lean_box(v_res_263_);
return v_r_264_;
}
}
LEAN_EXPORT lean_object* l_hdK___lam__0(lean_object* v_c_265_, lean_object* v_x_266_, lean_object* v_x_267_){
_start:
{
lean_inc_ref(v_c_265_);
return v_c_265_;
}
}
LEAN_EXPORT lean_object* l_hdK___lam__0___boxed(lean_object* v_c_268_, lean_object* v_x_269_, lean_object* v_x_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_hdK___lam__0(v_c_268_, v_x_269_, v_x_270_);
lean_dec_ref(v_x_270_);
lean_dec(v_x_269_);
lean_dec_ref(v_c_268_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_hdK(lean_object* v_l_276_){
_start:
{
lean_object* v___f_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___f_277_ = ((lean_object*)(l_hdK___closed__0));
v___x_278_ = ((lean_object*)(l_hdK___closed__1));
v___x_279_ = l_lrec___redArg(v___x_278_, v___f_277_, v_l_276_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_dz(lean_object* v_base_280_, lean_object* v_z_281_){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_282_ = l_allM;
v___x_283_ = lean_unsigned_to_nat(128u);
v___x_284_ = lean_nat_shiftr(v_z_281_, v___x_283_);
v___x_285_ = lean_nat_lxor(v___x_284_, v_z_281_);
lean_dec(v___x_284_);
v___x_286_ = lean_nat_lor(v___x_285_, v_base_280_);
lean_dec(v___x_285_);
v___x_287_ = lean_nat_sub(v___x_282_, v___x_286_);
lean_dec(v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_dz___boxed(lean_object* v_base_288_, lean_object* v_z_289_){
_start:
{
lean_object* v_res_290_; 
v_res_290_ = l_dz(v_base_288_, v_z_289_);
lean_dec(v_z_289_);
lean_dec(v_base_288_);
return v_res_290_;
}
}
LEAN_EXPORT lean_object* l_keep2___lam__0(lean_object* v_b_291_, lean_object* v_r_292_, lean_object* v_a_293_, lean_object* v_z_294_, lean_object* v_tail_295_, lean_object* v_e2_296_, lean_object* v_x_297_){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; 
v___x_298_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_298_, 0, v_b_291_);
lean_ctor_set(v___x_298_, 1, v_r_292_);
v___x_299_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_299_, 0, v_a_293_);
lean_ctor_set(v___x_299_, 1, v___x_298_);
v___x_300_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_300_, 0, v_z_294_);
lean_ctor_set(v___x_300_, 1, v___x_299_);
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v_e2_296_);
lean_ctor_set(v___x_301_, 1, v___x_300_);
v___x_302_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v_tail_295_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_keep2___lam__0___boxed(lean_object* v_b_303_, lean_object* v_r_304_, lean_object* v_a_305_, lean_object* v_z_306_, lean_object* v_tail_307_, lean_object* v_e2_308_, lean_object* v_x_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_keep2___lam__0(v_b_303_, v_r_304_, v_a_305_, v_z_306_, v_tail_307_, v_e2_308_, v_x_309_);
lean_dec(v_x_309_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_keep2(lean_object* v_e1_311_, lean_object* v_a_312_, lean_object* v_b_313_, lean_object* v_r_314_, lean_object* v_z_315_, lean_object* v_tail_316_){
_start:
{
lean_object* v_zero_317_; uint8_t v_isZero_318_; 
v_zero_317_ = lean_unsigned_to_nat(0u);
v_isZero_318_ = lean_nat_dec_eq(v_e1_311_, v_zero_317_);
if (v_isZero_318_ == 1)
{
lean_dec(v_z_315_);
lean_dec(v_r_314_);
lean_dec(v_b_313_);
lean_dec(v_a_312_);
return v_tail_316_;
}
else
{
lean_object* v___f_319_; lean_object* v_one_320_; lean_object* v_n_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
lean_inc(v_tail_316_);
lean_inc(v_z_315_);
lean_inc(v_a_312_);
lean_inc(v_r_314_);
lean_inc(v_b_313_);
v___f_319_ = lean_alloc_closure((void*)(l_keep2___lam__0___boxed), 7, 5);
lean_closure_set(v___f_319_, 0, v_b_313_);
lean_closure_set(v___f_319_, 1, v_r_314_);
lean_closure_set(v___f_319_, 2, v_a_312_);
lean_closure_set(v___f_319_, 3, v_z_315_);
lean_closure_set(v___f_319_, 4, v_tail_316_);
v_one_320_ = lean_unsigned_to_nat(1u);
v_n_321_ = lean_nat_sub(v_e1_311_, v_one_320_);
v___x_322_ = l_nrecR___redArg(v_tail_316_, v___f_319_, v_n_321_);
v___x_323_ = l_keep2___lam__0(v_b_313_, v_r_314_, v_a_312_, v_z_315_, v_tail_316_, v_n_321_, v___x_322_);
lean_dec(v___x_322_);
return v___x_323_;
}
}
}
LEAN_EXPORT lean_object* l_keep2___boxed(lean_object* v_e1_324_, lean_object* v_a_325_, lean_object* v_b_326_, lean_object* v_r_327_, lean_object* v_z_328_, lean_object* v_tail_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_keep2(v_e1_324_, v_a_325_, v_b_326_, v_r_327_, v_z_328_, v_tail_329_);
lean_dec(v_e1_324_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_keepB(lean_object* v_e1_331_, lean_object* v_a_332_, lean_object* v_b_333_, lean_object* v_r_334_, lean_object* v_base_335_, lean_object* v_z_336_, lean_object* v_tail_337_){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_338_ = l_sp(v_b_333_);
v___x_339_ = lean_nat_lor(v_base_335_, v___x_338_);
lean_dec(v___x_338_);
v___x_340_ = l_dz(v___x_339_, v_z_336_);
lean_dec(v___x_339_);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_nat_dec_eq(v___x_340_, v___x_341_);
lean_dec(v___x_340_);
if (v___x_342_ == 0)
{
lean_object* v___x_343_; 
v___x_343_ = l_keep2(v_e1_331_, v_a_332_, v_b_333_, v_r_334_, v_z_336_, v_tail_337_);
lean_dec(v_e1_331_);
return v___x_343_;
}
else
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; 
lean_inc(v_r_334_);
lean_inc(v_b_333_);
v___x_344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_344_, 0, v_b_333_);
lean_ctor_set(v___x_344_, 1, v_r_334_);
lean_inc(v_z_336_);
v___x_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_345_, 0, v_z_336_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
lean_inc(v_e1_331_);
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v_e1_331_);
lean_ctor_set(v___x_346_, 1, v___x_345_);
v___x_347_ = l_keep2(v_e1_331_, v_a_332_, v_b_333_, v_r_334_, v_z_336_, v_tail_337_);
lean_dec(v_e1_331_);
v___x_348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_346_);
lean_ctor_set(v___x_348_, 1, v___x_347_);
return v___x_348_;
}
}
}
LEAN_EXPORT lean_object* l_keepB___boxed(lean_object* v_e1_349_, lean_object* v_a_350_, lean_object* v_b_351_, lean_object* v_r_352_, lean_object* v_base_353_, lean_object* v_z_354_, lean_object* v_tail_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_keepB(v_e1_349_, v_a_350_, v_b_351_, v_r_352_, v_base_353_, v_z_354_, v_tail_355_);
lean_dec(v_base_353_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_keepA(lean_object* v_e1_357_, lean_object* v_a_358_, lean_object* v_b_359_, lean_object* v_r_360_, lean_object* v_base_361_, lean_object* v_z_362_, lean_object* v_tail_363_){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_364_ = l_sp(v_a_358_);
v___x_365_ = lean_nat_lor(v_base_361_, v___x_364_);
lean_dec(v___x_364_);
v___x_366_ = l_dz(v___x_365_, v_z_362_);
lean_dec(v___x_365_);
v___x_367_ = lean_unsigned_to_nat(0u);
v___x_368_ = lean_nat_dec_eq(v___x_366_, v___x_367_);
lean_dec(v___x_366_);
if (v___x_368_ == 0)
{
lean_object* v___x_369_; 
v___x_369_ = l_keepB(v_e1_357_, v_a_358_, v_b_359_, v_r_360_, v_base_361_, v_z_362_, v_tail_363_);
return v___x_369_;
}
else
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
lean_inc(v_r_360_);
lean_inc(v_a_358_);
v___x_370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_370_, 0, v_a_358_);
lean_ctor_set(v___x_370_, 1, v_r_360_);
lean_inc(v_z_362_);
v___x_371_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_371_, 0, v_z_362_);
lean_ctor_set(v___x_371_, 1, v___x_370_);
lean_inc(v_e1_357_);
v___x_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_372_, 0, v_e1_357_);
lean_ctor_set(v___x_372_, 1, v___x_371_);
v___x_373_ = l_keepB(v_e1_357_, v_a_358_, v_b_359_, v_r_360_, v_base_361_, v_z_362_, v_tail_363_);
v___x_374_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_374_, 0, v___x_372_);
lean_ctor_set(v___x_374_, 1, v___x_373_);
return v___x_374_;
}
}
}
LEAN_EXPORT lean_object* l_keepA___boxed(lean_object* v_e1_375_, lean_object* v_a_376_, lean_object* v_b_377_, lean_object* v_r_378_, lean_object* v_base_379_, lean_object* v_z_380_, lean_object* v_tail_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_keepA(v_e1_375_, v_a_376_, v_b_377_, v_r_378_, v_base_379_, v_z_380_, v_tail_381_);
lean_dec(v_base_379_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_keeps(lean_object* v_e_383_, lean_object* v_a_384_, lean_object* v_b_385_, lean_object* v_r_386_, lean_object* v_base_387_, lean_object* v_z_388_, lean_object* v_tail_389_){
_start:
{
lean_object* v_zero_390_; uint8_t v_isZero_391_; 
v_zero_390_ = lean_unsigned_to_nat(0u);
v_isZero_391_ = lean_nat_dec_eq(v_e_383_, v_zero_390_);
if (v_isZero_391_ == 1)
{
lean_dec(v_z_388_);
lean_dec(v_r_386_);
lean_dec(v_b_385_);
lean_dec(v_a_384_);
return v_tail_389_;
}
else
{
lean_object* v_one_392_; lean_object* v_n_393_; lean_object* v___x_394_; 
v_one_392_ = lean_unsigned_to_nat(1u);
v_n_393_ = lean_nat_sub(v_e_383_, v_one_392_);
v___x_394_ = l_keepA(v_n_393_, v_a_384_, v_b_385_, v_r_386_, v_base_387_, v_z_388_, v_tail_389_);
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l_keeps___boxed(lean_object* v_e_395_, lean_object* v_a_396_, lean_object* v_b_397_, lean_object* v_r_398_, lean_object* v_base_399_, lean_object* v_z_400_, lean_object* v_tail_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_keeps(v_e_395_, v_a_396_, v_b_397_, v_r_398_, v_base_399_, v_z_400_, v_tail_401_);
lean_dec(v_base_399_);
lean_dec(v_e_395_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_cand0(lean_object* v_e_403_, lean_object* v_a_404_, lean_object* v_b_405_, lean_object* v_r_406_, lean_object* v_base_407_, lean_object* v_z_408_, lean_object* v_tail_409_){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; uint8_t v___x_412_; 
v___x_410_ = l_dz(v_base_407_, v_z_408_);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = lean_nat_dec_eq(v___x_410_, v___x_411_);
lean_dec(v___x_410_);
if (v___x_412_ == 0)
{
lean_object* v___x_413_; 
v___x_413_ = l_keeps(v_e_403_, v_a_404_, v_b_405_, v_r_406_, v_base_407_, v_z_408_, v_tail_409_);
lean_dec(v_e_403_);
return v___x_413_;
}
else
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
lean_inc(v_r_406_);
lean_inc(v_z_408_);
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v_z_408_);
lean_ctor_set(v___x_414_, 1, v_r_406_);
lean_inc(v_e_403_);
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v_e_403_);
lean_ctor_set(v___x_415_, 1, v___x_414_);
v___x_416_ = l_keeps(v_e_403_, v_a_404_, v_b_405_, v_r_406_, v_base_407_, v_z_408_, v_tail_409_);
lean_dec(v_e_403_);
v___x_417_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_417_, 0, v___x_415_);
lean_ctor_set(v___x_417_, 1, v___x_416_);
return v___x_417_;
}
}
}
LEAN_EXPORT lean_object* l_cand0___boxed(lean_object* v_e_418_, lean_object* v_a_419_, lean_object* v_b_420_, lean_object* v_r_421_, lean_object* v_base_422_, lean_object* v_z_423_, lean_object* v_tail_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_cand0(v_e_418_, v_a_419_, v_b_420_, v_r_421_, v_base_422_, v_z_423_, v_tail_424_);
lean_dec(v_base_422_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_cand(lean_object* v_e_426_, lean_object* v_thr_427_, lean_object* v_a_428_, lean_object* v_b_429_, lean_object* v_ws_430_, lean_object* v_r_431_, lean_object* v_base_432_, lean_object* v_z_433_, lean_object* v_tail_434_){
_start:
{
uint8_t v___x_435_; 
v___x_435_ = lean_nat_dec_le(v_thr_427_, v_z_433_);
if (v___x_435_ == 0)
{
lean_dec(v_z_433_);
lean_dec(v_r_431_);
lean_dec(v_ws_430_);
lean_dec(v_b_429_);
lean_dec(v_a_428_);
lean_dec(v_e_426_);
return v_tail_434_;
}
else
{
uint8_t v___x_436_; 
lean_inc(v_z_433_);
v___x_436_ = l_memN(v_z_433_, v_ws_430_);
if (v___x_436_ == 0)
{
lean_object* v___x_437_; 
v___x_437_ = l_cand0(v_e_426_, v_a_428_, v_b_429_, v_r_431_, v_base_432_, v_z_433_, v_tail_434_);
return v___x_437_;
}
else
{
lean_dec(v_z_433_);
lean_dec(v_r_431_);
lean_dec(v_b_429_);
lean_dec(v_a_428_);
lean_dec(v_e_426_);
return v_tail_434_;
}
}
}
}
LEAN_EXPORT lean_object* l_cand___boxed(lean_object* v_e_438_, lean_object* v_thr_439_, lean_object* v_a_440_, lean_object* v_b_441_, lean_object* v_ws_442_, lean_object* v_r_443_, lean_object* v_base_444_, lean_object* v_z_445_, lean_object* v_tail_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l_cand(v_e_438_, v_thr_439_, v_a_440_, v_b_441_, v_ws_442_, v_r_443_, v_base_444_, v_z_445_, v_tail_446_);
lean_dec(v_base_444_);
lean_dec(v_thr_439_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_opsN(lean_object* v_a_448_, lean_object* v_b_449_){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_450_ = lean_nat_land(v_a_448_, v_b_449_);
v___x_451_ = lean_nat_lor(v_a_448_, v_b_449_);
v___x_452_ = lean_nat_lxor(v_a_448_, v___x_450_);
v___x_453_ = lean_nat_lxor(v_b_449_, v___x_450_);
v___x_454_ = lean_box(0);
v___x_455_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_455_, 0, v___x_453_);
lean_ctor_set(v___x_455_, 1, v___x_454_);
v___x_456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_456_, 0, v___x_452_);
lean_ctor_set(v___x_456_, 1, v___x_455_);
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v___x_451_);
lean_ctor_set(v___x_457_, 1, v___x_456_);
v___x_458_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_450_);
lean_ctor_set(v___x_458_, 1, v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_opsN___boxed(lean_object* v_a_459_, lean_object* v_b_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_opsN(v_a_459_, v_b_460_);
lean_dec(v_b_460_);
lean_dec(v_a_459_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_pairKS(lean_object* v_e_462_, lean_object* v_thr_463_, lean_object* v_a_464_, lean_object* v_b_465_, lean_object* v_ws_466_, lean_object* v_r_467_, lean_object* v_base_468_, lean_object* v_tail_469_){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_470_ = lean_nat_land(v_a_464_, v_b_465_);
v___x_471_ = lean_nat_lor(v_a_464_, v_b_465_);
v___x_472_ = lean_nat_lxor(v_a_464_, v___x_470_);
v___x_473_ = lean_nat_lxor(v_b_465_, v___x_470_);
lean_inc_n(v_r_467_, 3);
lean_inc_n(v_ws_466_, 3);
lean_inc_n(v_b_465_, 3);
lean_inc_n(v_a_464_, 3);
lean_inc_n(v_e_462_, 3);
v___x_474_ = l_cand(v_e_462_, v_thr_463_, v_a_464_, v_b_465_, v_ws_466_, v_r_467_, v_base_468_, v___x_473_, v_tail_469_);
v___x_475_ = l_cand(v_e_462_, v_thr_463_, v_a_464_, v_b_465_, v_ws_466_, v_r_467_, v_base_468_, v___x_472_, v___x_474_);
v___x_476_ = l_cand(v_e_462_, v_thr_463_, v_a_464_, v_b_465_, v_ws_466_, v_r_467_, v_base_468_, v___x_471_, v___x_475_);
v___x_477_ = l_cand(v_e_462_, v_thr_463_, v_a_464_, v_b_465_, v_ws_466_, v_r_467_, v_base_468_, v___x_470_, v___x_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_pairKS___boxed(lean_object* v_e_478_, lean_object* v_thr_479_, lean_object* v_a_480_, lean_object* v_b_481_, lean_object* v_ws_482_, lean_object* v_r_483_, lean_object* v_base_484_, lean_object* v_tail_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_pairKS(v_e_478_, v_thr_479_, v_a_480_, v_b_481_, v_ws_482_, v_r_483_, v_base_484_, v_tail_485_);
lean_dec(v_base_484_);
lean_dec(v_thr_479_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* l_forceN(lean_object* v_z_487_, lean_object* v_k_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = lean_apply_1(v_k_488_, v_z_487_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_revK___lam__0(lean_object* v_k_490_, lean_object* v_acc_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = lean_apply_1(v_k_490_, v_acc_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_revK___lam__1(lean_object* v_p_493_, lean_object* v_x_494_, lean_object* v_ih_495_, lean_object* v_acc_496_){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_497_, 0, v_p_493_);
lean_ctor_set(v___x_497_, 1, v_acc_496_);
v___x_498_ = lean_apply_1(v_ih_495_, v___x_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_revK___lam__1___boxed(lean_object* v_p_499_, lean_object* v_x_500_, lean_object* v_ih_501_, lean_object* v_acc_502_){
_start:
{
lean_object* v_res_503_; 
v_res_503_ = l_revK___lam__1(v_p_499_, v_x_500_, v_ih_501_, v_acc_502_);
lean_dec(v_x_500_);
return v_res_503_;
}
}
LEAN_EXPORT lean_object* l_revK(lean_object* v_pre_505_, lean_object* v_acc_506_, lean_object* v_k_507_){
_start:
{
lean_object* v___f_508_; lean_object* v___f_509_; lean_object* v___x_10__overap_510_; lean_object* v___x_511_; 
v___f_508_ = lean_alloc_closure((void*)(l_revK___lam__0), 2, 1);
lean_closure_set(v___f_508_, 0, v_k_507_);
v___f_509_ = ((lean_object*)(l_revK___closed__0));
v___x_10__overap_510_ = l_lrec___redArg(v___f_508_, v___f_509_, v_pre_505_);
lean_dec_ref(v___f_508_);
v___x_511_ = lean_apply_1(v___x_10__overap_510_, v_acc_506_);
return v___x_511_;
}
}
LEAN_EXPORT lean_object* l_insK___lam__0(lean_object* v_x_512_, lean_object* v_k_513_, lean_object* v_pre_514_){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_515_ = lean_box(0);
v___x_516_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_516_, 0, v_x_512_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
v___x_517_ = l_revK(v_pre_514_, v___x_516_, v_k_513_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_insK___lam__1(lean_object* v_x_518_, lean_object* v_k_519_, lean_object* v_y_520_, lean_object* v_ys_521_, lean_object* v_ih_522_, lean_object* v_pre_523_){
_start:
{
uint8_t v___x_524_; 
v___x_524_ = lean_nat_dec_le(v_x_518_, v_y_520_);
if (v___x_524_ == 0)
{
lean_object* v___x_525_; lean_object* v___x_526_; 
lean_dec(v_ys_521_);
lean_dec_ref(v_k_519_);
lean_dec(v_x_518_);
v___x_525_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_525_, 0, v_y_520_);
lean_ctor_set(v___x_525_, 1, v_pre_523_);
v___x_526_ = lean_apply_1(v_ih_522_, v___x_525_);
return v___x_526_;
}
else
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
lean_dec_ref(v_ih_522_);
v___x_527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_527_, 0, v_y_520_);
lean_ctor_set(v___x_527_, 1, v_ys_521_);
v___x_528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_528_, 0, v_x_518_);
lean_ctor_set(v___x_528_, 1, v___x_527_);
v___x_529_ = l_revK(v_pre_523_, v___x_528_, v_k_519_);
return v___x_529_;
}
}
}
LEAN_EXPORT lean_object* l_insK(lean_object* v_x_530_, lean_object* v_l_531_, lean_object* v_k_532_, lean_object* v_a_533_){
_start:
{
lean_object* v___f_534_; lean_object* v___f_535_; lean_object* v___x_32__overap_536_; lean_object* v___x_537_; 
lean_inc_ref(v_k_532_);
lean_inc(v_x_530_);
v___f_534_ = lean_alloc_closure((void*)(l_insK___lam__0), 3, 2);
lean_closure_set(v___f_534_, 0, v_x_530_);
lean_closure_set(v___f_534_, 1, v_k_532_);
v___f_535_ = lean_alloc_closure((void*)(l_insK___lam__1), 6, 2);
lean_closure_set(v___f_535_, 0, v_x_530_);
lean_closure_set(v___f_535_, 1, v_k_532_);
v___x_32__overap_536_ = l_lrec___redArg(v___f_534_, v___f_535_, v_l_531_);
lean_dec_ref(v___f_534_);
v___x_537_ = lean_apply_1(v___x_32__overap_536_, v_a_533_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_mkR___lam__0(lean_object* v_k_538_, lean_object* v___x_539_, lean_object* v_h_540_, lean_object* v_t_541_, lean_object* v_x_542_){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = l_insK(v_h_540_, v_t_541_, v_k_538_, v___x_539_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_mkR___lam__0___boxed(lean_object* v_k_544_, lean_object* v___x_545_, lean_object* v_h_546_, lean_object* v_t_547_, lean_object* v_x_548_){
_start:
{
lean_object* v_res_549_; 
v_res_549_ = l_mkR___lam__0(v_k_544_, v___x_545_, v_h_546_, v_t_547_, v_x_548_);
lean_dec(v_x_548_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_mkR___lam__1(lean_object* v_k_550_, lean_object* v_L_551_){
_start:
{
lean_object* v___x_552_; lean_object* v___f_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_552_ = lean_box(0);
lean_inc_ref(v_k_550_);
v___f_553_ = lean_alloc_closure((void*)(l_mkR___lam__0___boxed), 5, 2);
lean_closure_set(v___f_553_, 0, v_k_550_);
lean_closure_set(v___f_553_, 1, v___x_552_);
v___x_554_ = lean_apply_1(v_k_550_, v___x_552_);
v___x_555_ = l_lrec___redArg(v___x_554_, v___f_553_, v_L_551_);
lean_dec(v___x_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_mkR(lean_object* v_thr_556_, lean_object* v_sk_557_, lean_object* v_rest_558_, lean_object* v_k_559_){
_start:
{
lean_object* v_zero_560_; uint8_t v_isZero_561_; 
v_zero_560_ = lean_unsigned_to_nat(0u);
v_isZero_561_ = lean_nat_dec_eq(v_thr_556_, v_zero_560_);
if (v_isZero_561_ == 1)
{
lean_object* v___x_562_; 
v___x_562_ = l_revK(v_sk_557_, v_rest_558_, v_k_559_);
return v___x_562_;
}
else
{
lean_object* v___f_563_; lean_object* v___x_564_; 
v___f_563_ = lean_alloc_closure((void*)(l_mkR___lam__1), 2, 1);
lean_closure_set(v___f_563_, 0, v_k_559_);
v___x_564_ = l_revK(v_sk_557_, v_rest_558_, v___f_563_);
return v___x_564_;
}
}
}
LEAN_EXPORT lean_object* l_mkR___boxed(lean_object* v_thr_565_, lean_object* v_sk_566_, lean_object* v_rest_567_, lean_object* v_k_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_mkR(v_thr_565_, v_sk_566_, v_rest_567_, v_k_568_);
lean_dec(v_thr_565_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_sortK___lam__0(lean_object* v_k_570_){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_571_ = lean_box(0);
v___x_572_ = lean_apply_1(v_k_570_, v___x_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_sortK___lam__1(lean_object* v_x_573_, lean_object* v_k_574_, lean_object* v_s_575_){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = lean_box(0);
v___x_577_ = l_insK(v_x_573_, v_s_575_, v_k_574_, v___x_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_sortK___lam__2(lean_object* v_x_578_, lean_object* v_x_579_, lean_object* v_ih_580_, lean_object* v_k_581_){
_start:
{
lean_object* v___f_582_; lean_object* v___x_583_; 
v___f_582_ = lean_alloc_closure((void*)(l_sortK___lam__1), 3, 2);
lean_closure_set(v___f_582_, 0, v_x_578_);
lean_closure_set(v___f_582_, 1, v_k_581_);
v___x_583_ = lean_apply_1(v_ih_580_, v___f_582_);
return v___x_583_;
}
}
LEAN_EXPORT lean_object* l_sortK___lam__2___boxed(lean_object* v_x_584_, lean_object* v_x_585_, lean_object* v_ih_586_, lean_object* v_k_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_sortK___lam__2(v_x_584_, v_x_585_, v_ih_586_, v_k_587_);
lean_dec(v_x_585_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_sortK(lean_object* v_l_591_, lean_object* v_a_592_){
_start:
{
lean_object* v___f_593_; lean_object* v___f_594_; lean_object* v___x_19__overap_595_; lean_object* v___x_596_; 
v___f_593_ = ((lean_object*)(l_sortK___closed__0));
v___f_594_ = ((lean_object*)(l_sortK___closed__1));
v___x_19__overap_595_ = l_lrec___redArg(v___f_593_, v___f_594_, v_l_591_);
v___x_596_ = lean_apply_1(v___x_19__overap_595_, v_a_592_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_canonMap___lam__0(lean_object* v_z_597_, lean_object* v_fst_598_, lean_object* v_ih_599_, lean_object* v_s_600_){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; 
v___x_601_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_601_, 0, v_z_597_);
lean_ctor_set(v___x_601_, 1, v_s_600_);
v___x_602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_602_, 0, v_fst_598_);
lean_ctor_set(v___x_602_, 1, v___x_601_);
v___x_603_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_603_, 0, v___x_602_);
lean_ctor_set(v___x_603_, 1, v_ih_599_);
return v___x_603_;
}
}
LEAN_EXPORT lean_object* l_canonMap___lam__1(lean_object* v_fst_604_, lean_object* v_ih_605_, lean_object* v_z_606_, lean_object* v_t_607_, lean_object* v_x_608_){
_start:
{
lean_object* v___f_609_; lean_object* v___x_610_; 
v___f_609_ = lean_alloc_closure((void*)(l_canonMap___lam__0), 4, 3);
lean_closure_set(v___f_609_, 0, v_z_606_);
lean_closure_set(v___f_609_, 1, v_fst_604_);
lean_closure_set(v___f_609_, 2, v_ih_605_);
v___x_610_ = l_sortK(v_t_607_, v___f_609_);
return v___x_610_;
}
}
LEAN_EXPORT lean_object* l_canonMap___lam__1___boxed(lean_object* v_fst_611_, lean_object* v_ih_612_, lean_object* v_z_613_, lean_object* v_t_614_, lean_object* v_x_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l_canonMap___lam__1(v_fst_611_, v_ih_612_, v_z_613_, v_t_614_, v_x_615_);
lean_dec(v_x_615_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l_canonMap___lam__2(lean_object* v_c_617_, lean_object* v_x_618_, lean_object* v_ih_619_){
_start:
{
lean_object* v_fst_620_; lean_object* v_snd_621_; lean_object* v_zero_622_; uint8_t v_isZero_623_; 
v_fst_620_ = lean_ctor_get(v_c_617_, 0);
v_snd_621_ = lean_ctor_get(v_c_617_, 1);
v_zero_622_ = lean_unsigned_to_nat(0u);
v_isZero_623_ = lean_nat_dec_eq(v_fst_620_, v_zero_622_);
if (v_isZero_623_ == 1)
{
lean_object* v___f_624_; lean_object* v___x_625_; 
lean_inc(v_snd_621_);
lean_inc(v_fst_620_);
lean_dec_ref(v_c_617_);
lean_inc(v_ih_619_);
v___f_624_ = lean_alloc_closure((void*)(l_canonMap___lam__1___boxed), 5, 2);
lean_closure_set(v___f_624_, 0, v_fst_620_);
lean_closure_set(v___f_624_, 1, v_ih_619_);
v___x_625_ = l_lrec___redArg(v_ih_619_, v___f_624_, v_snd_621_);
lean_dec(v_ih_619_);
return v___x_625_;
}
else
{
lean_object* v___x_626_; 
v___x_626_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_626_, 0, v_c_617_);
lean_ctor_set(v___x_626_, 1, v_ih_619_);
return v___x_626_;
}
}
}
LEAN_EXPORT lean_object* l_canonMap___lam__2___boxed(lean_object* v_c_627_, lean_object* v_x_628_, lean_object* v_ih_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = l_canonMap___lam__2(v_c_627_, v_x_628_, v_ih_629_);
lean_dec(v_x_628_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* l_canonMap(lean_object* v_l_632_){
_start:
{
lean_object* v___f_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v___f_633_ = ((lean_object*)(l_canonMap___closed__0));
v___x_634_ = lean_box(0);
v___x_635_ = l_lrec___redArg(v___x_634_, v___f_633_, v_l_632_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_prodN___lam__0(lean_object* v_z_636_, lean_object* v_w_637_, lean_object* v_x_638_, lean_object* v_ih_639_){
_start:
{
lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_640_ = lean_nat_lxor(v_z_636_, v_w_637_);
v___x_641_ = lean_nat_mul(v_ih_639_, v___x_640_);
lean_dec(v___x_640_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_prodN___lam__0___boxed(lean_object* v_z_642_, lean_object* v_w_643_, lean_object* v_x_644_, lean_object* v_ih_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_prodN___lam__0(v_z_642_, v_w_643_, v_x_644_, v_ih_645_);
lean_dec(v_ih_645_);
lean_dec(v_x_644_);
lean_dec(v_w_643_);
lean_dec(v_z_642_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_prodN(lean_object* v_z_647_, lean_object* v_l_648_){
_start:
{
lean_object* v___f_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___f_649_ = lean_alloc_closure((void*)(l_prodN___lam__0___boxed), 4, 1);
lean_closure_set(v___f_649_, 0, v_z_647_);
v___x_650_ = lean_unsigned_to_nat(1u);
v___x_651_ = l_lrec___redArg(v___x_650_, v___f_649_, v_l_648_);
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_candZ(lean_object* v_thr_652_, lean_object* v_ws_653_, lean_object* v_r_654_, lean_object* v_base_655_, lean_object* v_z_656_, lean_object* v_tail_657_){
_start:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v___x_658_ = l_dz(v_base_655_, v_z_656_);
v___x_659_ = lean_nat_sub(v_thr_652_, v_z_656_);
v___x_660_ = lean_nat_add(v___x_658_, v___x_659_);
lean_dec(v___x_659_);
lean_dec(v___x_658_);
v___x_661_ = lean_unsigned_to_nat(0u);
v___x_662_ = lean_nat_dec_eq(v___x_660_, v___x_661_);
lean_dec(v___x_660_);
if (v___x_662_ == 0)
{
lean_dec(v_z_656_);
lean_dec(v_r_654_);
lean_dec(v_ws_653_);
return v_tail_657_;
}
else
{
lean_object* v___x_663_; uint8_t v___x_664_; 
lean_inc(v_z_656_);
v___x_663_ = l_prodN(v_z_656_, v_ws_653_);
v___x_664_ = lean_nat_dec_eq(v___x_663_, v___x_661_);
lean_dec(v___x_663_);
if (v___x_664_ == 0)
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_665_, 0, v_z_656_);
lean_ctor_set(v___x_665_, 1, v_r_654_);
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_661_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
lean_ctor_set(v___x_667_, 1, v_tail_657_);
return v___x_667_;
}
else
{
lean_dec(v_z_656_);
lean_dec(v_r_654_);
return v_tail_657_;
}
}
}
}
LEAN_EXPORT lean_object* l_candZ___boxed(lean_object* v_thr_668_, lean_object* v_ws_669_, lean_object* v_r_670_, lean_object* v_base_671_, lean_object* v_z_672_, lean_object* v_tail_673_){
_start:
{
lean_object* v_res_674_; 
v_res_674_ = l_candZ(v_thr_668_, v_ws_669_, v_r_670_, v_base_671_, v_z_672_, v_tail_673_);
lean_dec(v_base_671_);
lean_dec(v_thr_668_);
return v_res_674_;
}
}
LEAN_EXPORT lean_object* l_pairZ(lean_object* v_thr_675_, lean_object* v_a_676_, lean_object* v_b_677_, lean_object* v_ws_678_, lean_object* v_r_679_, lean_object* v_base_680_, lean_object* v_tail_681_){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_682_ = lean_nat_land(v_a_676_, v_b_677_);
v___x_683_ = lean_nat_lor(v_a_676_, v_b_677_);
v___x_684_ = lean_nat_lxor(v_a_676_, v___x_682_);
v___x_685_ = lean_nat_lxor(v_b_677_, v___x_682_);
lean_inc_n(v_r_679_, 3);
lean_inc_n(v_ws_678_, 3);
v___x_686_ = l_candZ(v_thr_675_, v_ws_678_, v_r_679_, v_base_680_, v___x_685_, v_tail_681_);
v___x_687_ = l_candZ(v_thr_675_, v_ws_678_, v_r_679_, v_base_680_, v___x_684_, v___x_686_);
v___x_688_ = l_candZ(v_thr_675_, v_ws_678_, v_r_679_, v_base_680_, v___x_683_, v___x_687_);
v___x_689_ = l_candZ(v_thr_675_, v_ws_678_, v_r_679_, v_base_680_, v___x_682_, v___x_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_pairZ___boxed(lean_object* v_thr_690_, lean_object* v_a_691_, lean_object* v_b_692_, lean_object* v_ws_693_, lean_object* v_r_694_, lean_object* v_base_695_, lean_object* v_tail_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_pairZ(v_thr_690_, v_a_691_, v_b_692_, v_ws_693_, v_r_694_, v_base_695_, v_tail_696_);
lean_dec(v_base_695_);
lean_dec(v_b_692_);
lean_dec(v_a_691_);
lean_dec(v_thr_690_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l_pairK(lean_object* v_e_698_, lean_object* v_thr_699_, lean_object* v_a_700_, lean_object* v_b_701_, lean_object* v_ws_702_, lean_object* v_r_703_, lean_object* v_base_704_, lean_object* v_tail_705_){
_start:
{
lean_object* v_zero_706_; uint8_t v_isZero_707_; 
v_zero_706_ = lean_unsigned_to_nat(0u);
v_isZero_707_ = lean_nat_dec_eq(v_e_698_, v_zero_706_);
if (v_isZero_707_ == 1)
{
lean_object* v___x_708_; 
lean_dec(v_e_698_);
v___x_708_ = l_pairZ(v_thr_699_, v_a_700_, v_b_701_, v_ws_702_, v_r_703_, v_base_704_, v_tail_705_);
lean_dec(v_b_701_);
lean_dec(v_a_700_);
return v___x_708_;
}
else
{
lean_object* v___x_709_; 
v___x_709_ = l_pairKS(v_e_698_, v_thr_699_, v_a_700_, v_b_701_, v_ws_702_, v_r_703_, v_base_704_, v_tail_705_);
return v___x_709_;
}
}
}
LEAN_EXPORT lean_object* l_pairK___boxed(lean_object* v_e_710_, lean_object* v_thr_711_, lean_object* v_a_712_, lean_object* v_b_713_, lean_object* v_ws_714_, lean_object* v_r_715_, lean_object* v_base_716_, lean_object* v_tail_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_pairK(v_e_710_, v_thr_711_, v_a_712_, v_b_713_, v_ws_714_, v_r_715_, v_base_716_, v_tail_717_);
lean_dec(v_base_716_);
lean_dec(v_thr_711_);
return v_res_718_;
}
}
LEAN_EXPORT uint8_t l_flt0(lean_object* v_a_719_, lean_object* v_b_720_, lean_object* v_base_721_){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_722_ = l_allM;
v___x_723_ = lean_nat_land(v_a_719_, v_b_720_);
v___x_724_ = lean_unsigned_to_nat(128u);
v___x_725_ = lean_nat_shiftr(v___x_723_, v___x_724_);
v___x_726_ = lean_nat_lxor(v___x_725_, v___x_723_);
lean_dec(v___x_723_);
lean_dec(v___x_725_);
v___x_727_ = lean_nat_lor(v___x_726_, v_base_721_);
v___x_728_ = lean_nat_sub(v___x_722_, v___x_727_);
lean_dec(v___x_727_);
v___x_729_ = lean_nat_shiftr(v_a_719_, v___x_724_);
v___x_730_ = lean_nat_lxor(v___x_729_, v_a_719_);
lean_dec(v___x_729_);
v___x_731_ = lean_nat_shiftr(v_b_720_, v___x_724_);
v___x_732_ = lean_nat_lxor(v___x_731_, v_b_720_);
lean_dec(v___x_731_);
v___x_733_ = lean_nat_lxor(v___x_730_, v___x_732_);
v___x_734_ = lean_nat_lxor(v___x_733_, v___x_726_);
lean_dec(v___x_733_);
v___x_735_ = lean_nat_lor(v___x_734_, v_base_721_);
lean_dec(v___x_734_);
v___x_736_ = lean_nat_sub(v___x_722_, v___x_735_);
lean_dec(v___x_735_);
v___x_737_ = lean_nat_mul(v___x_728_, v___x_736_);
lean_dec(v___x_736_);
lean_dec(v___x_728_);
v___x_738_ = lean_nat_lxor(v___x_730_, v___x_726_);
lean_dec(v___x_730_);
v___x_739_ = lean_nat_lor(v___x_738_, v_base_721_);
lean_dec(v___x_738_);
v___x_740_ = lean_nat_sub(v___x_722_, v___x_739_);
lean_dec(v___x_739_);
v___x_741_ = lean_nat_lxor(v___x_732_, v___x_726_);
lean_dec(v___x_726_);
lean_dec(v___x_732_);
v___x_742_ = lean_nat_lor(v___x_741_, v_base_721_);
lean_dec(v___x_741_);
v___x_743_ = lean_nat_sub(v___x_722_, v___x_742_);
lean_dec(v___x_742_);
v___x_744_ = lean_nat_mul(v___x_740_, v___x_743_);
lean_dec(v___x_743_);
lean_dec(v___x_740_);
v___x_745_ = lean_nat_mul(v___x_737_, v___x_744_);
lean_dec(v___x_744_);
lean_dec(v___x_737_);
v___x_746_ = lean_unsigned_to_nat(0u);
v___x_747_ = lean_nat_dec_eq(v___x_745_, v___x_746_);
lean_dec(v___x_745_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_flt0___boxed(lean_object* v_a_748_, lean_object* v_b_749_, lean_object* v_base_750_){
_start:
{
uint8_t v_res_751_; lean_object* v_r_752_; 
v_res_751_ = l_flt0(v_a_748_, v_b_749_, v_base_750_);
lean_dec(v_base_750_);
lean_dec(v_b_749_);
lean_dec(v_a_748_);
v_r_752_ = lean_box(v_res_751_);
return v_r_752_;
}
}
LEAN_EXPORT uint8_t l_fltT___redArg(){
_start:
{
uint8_t v___x_754_; 
v___x_754_ = 1;
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_fltT___redArg___boxed(lean_object* v___dummy_755_){
_start:
{
uint8_t v_res_756_; lean_object* v_r_757_; 
v_res_756_ = l_fltT___redArg();
v_r_757_ = lean_box(v_res_756_);
return v_r_757_;
}
}
LEAN_EXPORT uint8_t l_fltT(lean_object* v_x_758_, lean_object* v_x_759_, lean_object* v_x_760_){
_start:
{
uint8_t v___x_761_; 
v___x_761_ = 1;
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_fltT___boxed(lean_object* v_x_762_, lean_object* v_x_763_, lean_object* v_x_764_){
_start:
{
uint8_t v_res_765_; lean_object* v_r_766_; 
v_res_765_ = l_fltT(v_x_762_, v_x_763_, v_x_764_);
lean_dec(v_x_764_);
lean_dec(v_x_763_);
lean_dec(v_x_762_);
v_r_766_ = lean_box(v_res_765_);
return v_r_766_;
}
}
LEAN_EXPORT lean_object* l_innerK___lam__0(lean_object* v_x_767_, lean_object* v_x_768_, lean_object* v_tail_769_){
_start:
{
lean_inc(v_tail_769_);
return v_tail_769_;
}
}
LEAN_EXPORT lean_object* l_innerK___lam__0___boxed(lean_object* v_x_770_, lean_object* v_x_771_, lean_object* v_tail_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_innerK___lam__0(v_x_770_, v_x_771_, v_tail_772_);
lean_dec(v_tail_772_);
lean_dec(v_x_771_);
lean_dec(v_x_770_);
return v_res_773_;
}
}
LEAN_EXPORT lean_object* l_innerK___lam__1(lean_object* v_rest_774_, lean_object* v_acc_775_, lean_object* v_b_776_, lean_object* v_sk_777_, lean_object* v_ih_778_, lean_object* v_tail_779_, lean_object* v_e_780_, lean_object* v_thr_781_, lean_object* v_a_782_, lean_object* v_ws_783_, lean_object* v_r_784_){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_785_ = l_cutN(v_rest_774_);
v___x_786_ = lean_nat_lor(v_acc_775_, v___x_785_);
lean_dec(v___x_785_);
v___x_787_ = lean_unsigned_to_nat(128u);
v___x_788_ = lean_nat_shiftr(v_b_776_, v___x_787_);
v___x_789_ = lean_nat_lxor(v___x_788_, v_b_776_);
lean_dec(v___x_788_);
v___x_790_ = lean_nat_lor(v_acc_775_, v___x_789_);
lean_dec(v___x_789_);
lean_inc_n(v_b_776_, 2);
v___x_791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_791_, 0, v_b_776_);
lean_ctor_set(v___x_791_, 1, v_sk_777_);
v___x_792_ = lean_apply_3(v_ih_778_, v___x_790_, v___x_791_, v_tail_779_);
v___x_793_ = l_pairK(v_e_780_, v_thr_781_, v_a_782_, v_b_776_, v_ws_783_, v_r_784_, v___x_786_, v___x_792_);
lean_dec(v___x_786_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_innerK___lam__1___boxed(lean_object* v_rest_794_, lean_object* v_acc_795_, lean_object* v_b_796_, lean_object* v_sk_797_, lean_object* v_ih_798_, lean_object* v_tail_799_, lean_object* v_e_800_, lean_object* v_thr_801_, lean_object* v_a_802_, lean_object* v_ws_803_, lean_object* v_r_804_){
_start:
{
lean_object* v_res_805_; 
v_res_805_ = l_innerK___lam__1(v_rest_794_, v_acc_795_, v_b_796_, v_sk_797_, v_ih_798_, v_tail_799_, v_e_800_, v_thr_801_, v_a_802_, v_ws_803_, v_r_804_);
lean_dec(v_thr_801_);
lean_dec(v_b_796_);
lean_dec(v_acc_795_);
return v_res_805_;
}
}
LEAN_EXPORT lean_object* l_innerK___lam__2(lean_object* v_flt_806_, lean_object* v_a_807_, lean_object* v_e_808_, lean_object* v_thr_809_, lean_object* v_ws_810_, lean_object* v_b_811_, lean_object* v_rest_812_, lean_object* v_ih_813_, lean_object* v_acc_814_, lean_object* v_sk_815_, lean_object* v_tail_816_){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
lean_inc(v_rest_812_);
v___x_817_ = l_cutN(v_rest_812_);
v___x_818_ = lean_nat_lor(v_acc_814_, v___x_817_);
lean_dec(v___x_817_);
lean_inc(v_b_811_);
lean_inc(v_a_807_);
v___x_819_ = lean_apply_3(v_flt_806_, v_a_807_, v_b_811_, v___x_818_);
v___x_820_ = lean_unbox(v___x_819_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
lean_dec(v_rest_812_);
lean_dec(v_ws_810_);
lean_dec(v_thr_809_);
lean_dec(v_e_808_);
lean_dec(v_a_807_);
v___x_821_ = lean_unsigned_to_nat(128u);
v___x_822_ = lean_nat_shiftr(v_b_811_, v___x_821_);
v___x_823_ = lean_nat_lxor(v___x_822_, v_b_811_);
lean_dec(v___x_822_);
v___x_824_ = lean_nat_lor(v_acc_814_, v___x_823_);
lean_dec(v___x_823_);
lean_dec(v_acc_814_);
lean_inc(v_b_811_);
v___x_825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_825_, 0, v_b_811_);
lean_ctor_set(v___x_825_, 1, v_sk_815_);
v___x_826_ = lean_apply_3(v_ih_813_, v___x_824_, v___x_825_, v_tail_816_);
return v___x_826_;
}
else
{
lean_object* v___f_827_; lean_object* v___x_828_; 
lean_inc(v_thr_809_);
lean_inc(v_sk_815_);
lean_inc(v_b_811_);
lean_inc(v_rest_812_);
v___f_827_ = lean_alloc_closure((void*)(l_innerK___lam__1___boxed), 11, 10);
lean_closure_set(v___f_827_, 0, v_rest_812_);
lean_closure_set(v___f_827_, 1, v_acc_814_);
lean_closure_set(v___f_827_, 2, v_b_811_);
lean_closure_set(v___f_827_, 3, v_sk_815_);
lean_closure_set(v___f_827_, 4, v_ih_813_);
lean_closure_set(v___f_827_, 5, v_tail_816_);
lean_closure_set(v___f_827_, 6, v_e_808_);
lean_closure_set(v___f_827_, 7, v_thr_809_);
lean_closure_set(v___f_827_, 8, v_a_807_);
lean_closure_set(v___f_827_, 9, v_ws_810_);
v___x_828_ = l_mkR(v_thr_809_, v_sk_815_, v_rest_812_, v___f_827_);
lean_dec(v_thr_809_);
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l_innerK___lam__2___boxed(lean_object* v_flt_829_, lean_object* v_a_830_, lean_object* v_e_831_, lean_object* v_thr_832_, lean_object* v_ws_833_, lean_object* v_b_834_, lean_object* v_rest_835_, lean_object* v_ih_836_, lean_object* v_acc_837_, lean_object* v_sk_838_, lean_object* v_tail_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_innerK___lam__2(v_flt_829_, v_a_830_, v_e_831_, v_thr_832_, v_ws_833_, v_b_834_, v_rest_835_, v_ih_836_, v_acc_837_, v_sk_838_, v_tail_839_);
lean_dec(v_b_834_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_innerK(lean_object* v_flt_842_, lean_object* v_e_843_, lean_object* v_thr_844_, lean_object* v_ws_845_, lean_object* v_a_846_, lean_object* v_post_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_){
_start:
{
lean_object* v___f_851_; lean_object* v___f_852_; lean_object* v___x_61__overap_853_; lean_object* v___x_854_; 
v___f_851_ = ((lean_object*)(l_innerK___closed__0));
v___f_852_ = lean_alloc_closure((void*)(l_innerK___lam__2___boxed), 11, 5);
lean_closure_set(v___f_852_, 0, v_flt_842_);
lean_closure_set(v___f_852_, 1, v_a_846_);
lean_closure_set(v___f_852_, 2, v_e_843_);
lean_closure_set(v___f_852_, 3, v_thr_844_);
lean_closure_set(v___f_852_, 4, v_ws_845_);
v___x_61__overap_853_ = l_lrec___redArg(v___f_851_, v___f_852_, v_post_847_);
v___x_854_ = lean_apply_3(v___x_61__overap_853_, v_a_848_, v_a_849_, v_a_850_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_outerK___lam__1(lean_object* v_flt_855_, lean_object* v_e_856_, lean_object* v_thr_857_, lean_object* v_ws_858_, lean_object* v_a_859_, lean_object* v_post_860_, lean_object* v_ih_861_, lean_object* v_acc_862_, lean_object* v_pre_863_, lean_object* v_tail_864_){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v___x_865_ = lean_unsigned_to_nat(128u);
v___x_866_ = lean_nat_shiftr(v_a_859_, v___x_865_);
v___x_867_ = lean_nat_lxor(v___x_866_, v_a_859_);
lean_dec(v___x_866_);
v___x_868_ = lean_nat_lor(v_acc_862_, v___x_867_);
lean_dec(v___x_867_);
lean_inc(v_pre_863_);
lean_inc(v_a_859_);
v___x_869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_869_, 0, v_a_859_);
lean_ctor_set(v___x_869_, 1, v_pre_863_);
v___x_870_ = lean_apply_3(v_ih_861_, v___x_868_, v___x_869_, v_tail_864_);
v___x_871_ = l_innerK(v_flt_855_, v_e_856_, v_thr_857_, v_ws_858_, v_a_859_, v_post_860_, v_acc_862_, v_pre_863_, v___x_870_);
return v___x_871_;
}
}
LEAN_EXPORT lean_object* l_outerK(lean_object* v_flt_872_, lean_object* v_e_873_, lean_object* v_thr_874_, lean_object* v_ws_875_, lean_object* v_post_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_){
_start:
{
lean_object* v___f_880_; lean_object* v___f_881_; lean_object* v___x_19__overap_882_; lean_object* v___x_883_; 
v___f_880_ = ((lean_object*)(l_innerK___closed__0));
v___f_881_ = lean_alloc_closure((void*)(l_outerK___lam__1), 10, 4);
lean_closure_set(v___f_881_, 0, v_flt_872_);
lean_closure_set(v___f_881_, 1, v_e_873_);
lean_closure_set(v___f_881_, 2, v_thr_874_);
lean_closure_set(v___f_881_, 3, v_ws_875_);
v___x_19__overap_882_ = l_lrec___redArg(v___f_880_, v___f_881_, v_post_876_);
v___x_883_ = lean_apply_3(v___x_19__overap_882_, v_a_877_, v_a_878_, v_a_879_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_kidsG(lean_object* v_flt_884_, lean_object* v_e_885_, lean_object* v_h_886_, lean_object* v_t_887_, lean_object* v_ws_888_){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v___x_889_ = lean_unsigned_to_nat(0u);
v___x_890_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
v___x_891_ = lean_box(0);
v___x_892_ = lean_unsigned_to_nat(128u);
v___x_893_ = lean_nat_shiftr(v_h_886_, v___x_892_);
v___x_894_ = lean_nat_lxor(v___x_893_, v_h_886_);
lean_dec(v___x_893_);
v___x_895_ = lean_nat_lor(v___x_890_, v___x_894_);
lean_dec(v___x_894_);
lean_inc_n(v_h_886_, 2);
v___x_896_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_896_, 0, v_h_886_);
lean_ctor_set(v___x_896_, 1, v___x_891_);
lean_inc(v_t_887_);
lean_inc(v_ws_888_);
lean_inc(v_e_885_);
lean_inc_ref(v_flt_884_);
v___x_897_ = l_outerK(v_flt_884_, v_e_885_, v_h_886_, v_ws_888_, v_t_887_, v___x_895_, v___x_896_, v___x_891_);
v___x_898_ = l_innerK(v_flt_884_, v_e_885_, v___x_889_, v_ws_888_, v_h_886_, v_t_887_, v___x_890_, v___x_891_, v___x_897_);
return v___x_898_;
}
}
LEAN_EXPORT uint8_t l_kids___lam__0(lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
uint8_t v___x_902_; 
v___x_902_ = 1;
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_kids___lam__0___boxed(lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
uint8_t v_res_906_; lean_object* v_r_907_; 
v_res_906_ = l_kids___lam__0(v___y_903_, v___y_904_, v___y_905_);
lean_dec(v___y_905_);
lean_dec(v___y_904_);
lean_dec(v___y_903_);
v_r_907_ = lean_box(v_res_906_);
return v_r_907_;
}
}
LEAN_EXPORT lean_object* l_kids___lam__1(lean_object* v___f_908_, lean_object* v_e_909_, lean_object* v_h_910_, lean_object* v_t_911_, lean_object* v_ws_912_, lean_object* v_x_913_, lean_object* v_x_914_){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = l_kidsG(v___f_908_, v_e_909_, v_h_910_, v_t_911_, v_ws_912_);
v___x_916_ = l_canonMap(v___x_915_);
return v___x_916_;
}
}
LEAN_EXPORT lean_object* l_kids___lam__1___boxed(lean_object* v___f_917_, lean_object* v_e_918_, lean_object* v_h_919_, lean_object* v_t_920_, lean_object* v_ws_921_, lean_object* v_x_922_, lean_object* v_x_923_){
_start:
{
lean_object* v_res_924_; 
v_res_924_ = l_kids___lam__1(v___f_917_, v_e_918_, v_h_919_, v_t_920_, v_ws_921_, v_x_922_, v_x_923_);
lean_dec(v_x_923_);
lean_dec(v_x_922_);
return v_res_924_;
}
}
LEAN_EXPORT lean_object* l_kids___lam__2(lean_object* v_e_926_, lean_object* v_ws_927_, lean_object* v___f_928_, lean_object* v_h_929_, lean_object* v_t_930_, lean_object* v_x_931_){
_start:
{
lean_object* v_zero_932_; uint8_t v_isZero_933_; 
v_zero_932_ = lean_unsigned_to_nat(0u);
v_isZero_933_ = lean_nat_dec_eq(v_e_926_, v_zero_932_);
if (v_isZero_933_ == 1)
{
lean_object* v___x_934_; lean_object* v___x_935_; 
lean_dec_ref(v___f_928_);
v___x_934_ = ((lean_object*)(l_kids___lam__2___closed__0));
v___x_935_ = l_kidsG(v___x_934_, v_e_926_, v_h_929_, v_t_930_, v_ws_927_);
return v___x_935_;
}
else
{
lean_object* v___f_936_; lean_object* v_one_937_; lean_object* v_n_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
lean_inc_n(v_ws_927_, 2);
lean_inc_n(v_t_930_, 2);
lean_inc_n(v_h_929_, 2);
lean_inc_n(v_e_926_, 2);
lean_inc_ref(v___f_928_);
v___f_936_ = lean_alloc_closure((void*)(l_kids___lam__1___boxed), 7, 5);
lean_closure_set(v___f_936_, 0, v___f_928_);
lean_closure_set(v___f_936_, 1, v_e_926_);
lean_closure_set(v___f_936_, 2, v_h_929_);
lean_closure_set(v___f_936_, 3, v_t_930_);
lean_closure_set(v___f_936_, 4, v_ws_927_);
v_one_937_ = lean_unsigned_to_nat(1u);
v_n_938_ = lean_nat_sub(v_e_926_, v_one_937_);
v___x_939_ = ((lean_object*)(l_kids___lam__2___closed__0));
v___x_940_ = l_kidsG(v___x_939_, v_e_926_, v_h_929_, v_t_930_, v_ws_927_);
v___x_941_ = l_nrecR___redArg(v___x_940_, v___f_936_, v_n_938_);
lean_dec(v___x_940_);
v___x_942_ = l_kids___lam__1(v___f_928_, v_e_926_, v_h_929_, v_t_930_, v_ws_927_, v_n_938_, v___x_941_);
lean_dec(v___x_941_);
lean_dec(v_n_938_);
return v___x_942_;
}
}
}
LEAN_EXPORT lean_object* l_kids___lam__2___boxed(lean_object* v_e_943_, lean_object* v_ws_944_, lean_object* v___f_945_, lean_object* v_h_946_, lean_object* v_t_947_, lean_object* v_x_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_kids___lam__2(v_e_943_, v_ws_944_, v___f_945_, v_h_946_, v_t_947_, v_x_948_);
lean_dec(v_x_948_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l_kids(lean_object* v_e_951_, lean_object* v_ws_952_){
_start:
{
lean_object* v___f_953_; lean_object* v___f_954_; lean_object* v___x_955_; lean_object* v___x_956_; 
v___f_953_ = ((lean_object*)(l_kids___closed__0));
lean_inc(v_ws_952_);
v___f_954_ = lean_alloc_closure((void*)(l_kids___lam__2___boxed), 6, 3);
lean_closure_set(v___f_954_, 0, v_e_951_);
lean_closure_set(v___f_954_, 1, v_ws_952_);
lean_closure_set(v___f_954_, 2, v___f_953_);
v___x_955_ = lean_box(0);
v___x_956_ = l_lrec___redArg(v___x_955_, v___f_954_, v_ws_952_);
return v___x_956_;
}
}
LEAN_EXPORT lean_object* l_kidsRoot___lam__1(lean_object* v___f_957_, lean_object* v_e_958_, lean_object* v_ws_959_, lean_object* v_x_960_, lean_object* v_x_961_){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_962_ = lean_unsigned_to_nat(0u);
v___x_963_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
v___x_964_ = lean_box(0);
lean_inc(v_ws_959_);
v___x_965_ = l_outerK(v___f_957_, v_e_958_, v___x_962_, v_ws_959_, v_ws_959_, v___x_963_, v___x_964_, v___x_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_kidsRoot___lam__1___boxed(lean_object* v___f_966_, lean_object* v_e_967_, lean_object* v_ws_968_, lean_object* v_x_969_, lean_object* v_x_970_){
_start:
{
lean_object* v_res_971_; 
v_res_971_ = l_kidsRoot___lam__1(v___f_966_, v_e_967_, v_ws_968_, v_x_969_, v_x_970_);
lean_dec(v_x_970_);
lean_dec(v_x_969_);
return v_res_971_;
}
}
LEAN_EXPORT lean_object* l_kidsRoot(lean_object* v_e_972_, lean_object* v_ws_973_){
_start:
{
lean_object* v_zero_974_; uint8_t v_isZero_975_; 
v_zero_974_ = lean_unsigned_to_nat(0u);
v_isZero_975_ = lean_nat_dec_eq(v_e_972_, v_zero_974_);
if (v_isZero_975_ == 1)
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; 
v___x_976_ = ((lean_object*)(l_kids___lam__2___closed__0));
v___x_977_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
v___x_978_ = lean_box(0);
lean_inc(v_ws_973_);
v___x_979_ = l_outerK(v___x_976_, v_e_972_, v_zero_974_, v_ws_973_, v_ws_973_, v___x_977_, v___x_978_, v___x_978_);
v___x_980_ = l_canonMap(v___x_979_);
return v___x_980_;
}
else
{
lean_object* v___f_981_; lean_object* v___f_982_; lean_object* v_one_983_; lean_object* v_n_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; 
v___f_981_ = ((lean_object*)(l_kids___closed__0));
lean_inc_n(v_ws_973_, 3);
lean_inc_n(v_e_972_, 2);
v___f_982_ = lean_alloc_closure((void*)(l_kidsRoot___lam__1___boxed), 5, 3);
lean_closure_set(v___f_982_, 0, v___f_981_);
lean_closure_set(v___f_982_, 1, v_e_972_);
lean_closure_set(v___f_982_, 2, v_ws_973_);
v_one_983_ = lean_unsigned_to_nat(1u);
v_n_984_ = lean_nat_sub(v_e_972_, v_one_983_);
v___x_985_ = ((lean_object*)(l_kids___lam__2___closed__0));
v___x_986_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
v___x_987_ = lean_box(0);
v___x_988_ = l_outerK(v___x_985_, v_e_972_, v_zero_974_, v_ws_973_, v_ws_973_, v___x_986_, v___x_987_, v___x_987_);
v___x_989_ = l_nrecR___redArg(v___x_988_, v___f_982_, v_n_984_);
lean_dec(v___x_988_);
v___x_990_ = l_kidsRoot___lam__1(v___f_981_, v_e_972_, v_ws_973_, v_n_984_, v___x_989_);
lean_dec(v___x_989_);
lean_dec(v_n_984_);
v___x_991_ = l_canonMap(v___x_990_);
return v___x_991_;
}
}
}
LEAN_EXPORT uint8_t l_crossC___lam__0(lean_object* v_p_992_, lean_object* v_q_993_){
_start:
{
lean_object* v___x_994_; uint8_t v___x_995_; 
v___x_994_ = lean_unsigned_to_nat(0u);
v___x_995_ = lean_nat_dec_eq(v_p_992_, v___x_994_);
if (v___x_995_ == 0)
{
uint8_t v___x_996_; 
v___x_996_ = lean_nat_dec_eq(v_q_993_, v___x_994_);
if (v___x_996_ == 0)
{
uint8_t v___x_997_; 
v___x_997_ = 1;
return v___x_997_;
}
else
{
return v___x_995_;
}
}
else
{
uint8_t v___x_998_; 
v___x_998_ = 0;
return v___x_998_;
}
}
}
LEAN_EXPORT lean_object* l_crossC___lam__0___boxed(lean_object* v_p_999_, lean_object* v_q_1000_){
_start:
{
uint8_t v_res_1001_; lean_object* v_r_1002_; 
v_res_1001_ = l_crossC___lam__0(v_p_999_, v_q_1000_);
lean_dec(v_q_1000_);
lean_dec(v_p_999_);
v_r_1002_ = lean_box(v_res_1001_);
return v_r_1002_;
}
}
LEAN_EXPORT uint8_t l_crossC___lam__1(lean_object* v_w_1003_, lean_object* v_x_1004_, lean_object* v_ih_1005_, lean_object* v_p_1006_, lean_object* v_q_1007_){
_start:
{
lean_object* v___x_1008_; uint8_t v___x_1009_; 
v___x_1008_ = lean_unsigned_to_nat(0u);
v___x_1009_ = lean_nat_dec_eq(v_p_1006_, v___x_1008_);
if (v___x_1009_ == 0)
{
uint8_t v___x_1010_; 
v___x_1010_ = lean_nat_dec_eq(v_q_1007_, v___x_1008_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; uint8_t v___x_1016_; 
v___x_1011_ = lean_nat_land(v_p_1006_, v_w_1003_);
v___x_1012_ = lean_unsigned_to_nat(128u);
v___x_1013_ = lean_nat_shiftr(v_w_1003_, v___x_1012_);
v___x_1014_ = lean_nat_land(v_q_1007_, v___x_1013_);
lean_dec(v___x_1013_);
lean_inc_ref(v_ih_1005_);
lean_inc(v___x_1014_);
lean_inc(v___x_1011_);
v___x_1015_ = lean_apply_2(v_ih_1005_, v___x_1011_, v___x_1014_);
v___x_1016_ = lean_unbox(v___x_1015_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; uint8_t v___x_1020_; 
v___x_1017_ = lean_nat_lxor(v_p_1006_, v___x_1011_);
lean_dec(v___x_1011_);
v___x_1018_ = lean_nat_lxor(v_q_1007_, v___x_1014_);
lean_dec(v___x_1014_);
v___x_1019_ = lean_apply_2(v_ih_1005_, v___x_1017_, v___x_1018_);
v___x_1020_ = lean_unbox(v___x_1019_);
return v___x_1020_;
}
else
{
uint8_t v___x_1021_; 
lean_dec(v___x_1014_);
lean_dec(v___x_1011_);
lean_dec_ref(v_ih_1005_);
v___x_1021_ = lean_unbox(v___x_1015_);
return v___x_1021_;
}
}
else
{
lean_dec_ref(v_ih_1005_);
return v___x_1009_;
}
}
else
{
uint8_t v___x_1022_; 
lean_dec_ref(v_ih_1005_);
v___x_1022_ = 0;
return v___x_1022_;
}
}
}
LEAN_EXPORT lean_object* l_crossC___lam__1___boxed(lean_object* v_w_1023_, lean_object* v_x_1024_, lean_object* v_ih_1025_, lean_object* v_p_1026_, lean_object* v_q_1027_){
_start:
{
uint8_t v_res_1028_; lean_object* v_r_1029_; 
v_res_1028_ = l_crossC___lam__1(v_w_1023_, v_x_1024_, v_ih_1025_, v_p_1026_, v_q_1027_);
lean_dec(v_q_1027_);
lean_dec(v_p_1026_);
lean_dec(v_x_1024_);
lean_dec(v_w_1023_);
v_r_1029_ = lean_box(v_res_1028_);
return v_r_1029_;
}
}
LEAN_EXPORT uint8_t l_crossC(lean_object* v_l_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_){
_start:
{
lean_object* v___f_1035_; lean_object* v___f_1036_; lean_object* v___x_162__overap_1037_; lean_object* v___x_1038_; uint8_t v___x_1039_; 
v___f_1035_ = ((lean_object*)(l_crossC___closed__0));
v___f_1036_ = ((lean_object*)(l_crossC___closed__1));
v___x_162__overap_1037_ = l_lrec___redArg(v___f_1035_, v___f_1036_, v_l_1032_);
v___x_1038_ = lean_apply_2(v___x_162__overap_1037_, v_a_1033_, v_a_1034_);
v___x_1039_ = lean_unbox(v___x_1038_);
lean_dec(v___x_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_crossC___boxed(lean_object* v_l_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
uint8_t v_res_1043_; lean_object* v_r_1044_; 
v_res_1043_ = l_crossC(v_l_1040_, v_a_1041_, v_a_1042_);
v_r_1044_ = lean_box(v_res_1043_);
return v_r_1044_;
}
}
LEAN_EXPORT uint8_t l_collOK___lam__0(lean_object* v_ws_1045_, uint8_t v_isZero_1046_, lean_object* v_x_1047_, uint8_t v_x_1048_){
_start:
{
lean_object* v___x_1049_; uint8_t v___x_1050_; 
v___x_1049_ = lean_obj_once(&l_fullM___closed__0, &l_fullM___closed__0_once, _init_l_fullM___closed__0);
v___x_1050_ = l_crossC(v_ws_1045_, v___x_1049_, v___x_1049_);
if (v___x_1050_ == 0)
{
uint8_t v___x_1051_; 
v___x_1051_ = 1;
return v___x_1051_;
}
else
{
return v_isZero_1046_;
}
}
}
LEAN_EXPORT lean_object* l_collOK___lam__0___boxed(lean_object* v_ws_1052_, lean_object* v_isZero_1053_, lean_object* v_x_1054_, lean_object* v_x_1055_){
_start:
{
uint8_t v_isZero_boxed_1056_; uint8_t v_x_56__boxed_1057_; uint8_t v_res_1058_; lean_object* v_r_1059_; 
v_isZero_boxed_1056_ = lean_unbox(v_isZero_1053_);
v_x_56__boxed_1057_ = lean_unbox(v_x_1055_);
v_res_1058_ = l_collOK___lam__0(v_ws_1052_, v_isZero_boxed_1056_, v_x_1054_, v_x_56__boxed_1057_);
lean_dec(v_x_1054_);
v_r_1059_ = lean_box(v_res_1058_);
return v_r_1059_;
}
}
LEAN_EXPORT uint8_t l_collOK(lean_object* v_c_1060_, lean_object* v_ws_1061_){
_start:
{
lean_object* v_zero_1062_; uint8_t v_isZero_1063_; 
v_zero_1062_ = lean_unsigned_to_nat(0u);
v_isZero_1063_ = lean_nat_dec_eq(v_c_1060_, v_zero_1062_);
if (v_isZero_1063_ == 1)
{
lean_dec(v_ws_1061_);
return v_isZero_1063_;
}
else
{
lean_object* v___x_1064_; lean_object* v___f_1065_; lean_object* v_one_1066_; lean_object* v_n_1067_; uint8_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; uint8_t v___x_1071_; uint8_t v___x_1072_; 
v___x_1064_ = lean_box(v_isZero_1063_);
lean_inc(v_ws_1061_);
v___f_1065_ = lean_alloc_closure((void*)(l_collOK___lam__0___boxed), 4, 2);
lean_closure_set(v___f_1065_, 0, v_ws_1061_);
lean_closure_set(v___f_1065_, 1, v___x_1064_);
v_one_1066_ = lean_unsigned_to_nat(1u);
v_n_1067_ = lean_nat_sub(v_c_1060_, v_one_1066_);
v___x_1068_ = 1;
v___x_1069_ = lean_box(v___x_1068_);
v___x_1070_ = l_nrecR___redArg(v___x_1069_, v___f_1065_, v_n_1067_);
lean_dec(v___x_1069_);
v___x_1071_ = lean_unbox(v___x_1070_);
lean_dec(v___x_1070_);
v___x_1072_ = l_collOK___lam__0(v_ws_1061_, v_isZero_1063_, v_n_1067_, v___x_1071_);
lean_dec(v_n_1067_);
return v___x_1072_;
}
}
}
LEAN_EXPORT lean_object* l_collOK___boxed(lean_object* v_c_1073_, lean_object* v_ws_1074_){
_start:
{
uint8_t v_res_1075_; lean_object* v_r_1076_; 
v_res_1075_ = l_collOK(v_c_1073_, v_ws_1074_);
lean_dec(v_c_1073_);
v_r_1076_ = lean_box(v_res_1075_);
return v_r_1076_;
}
}
LEAN_EXPORT uint8_t l_node___lam__0(lean_object* v_c_1077_, lean_object* v_x_1078_, lean_object* v_ih_1079_, lean_object* v_e_1080_, lean_object* v_ws_1081_){
_start:
{
uint8_t v___x_1082_; 
lean_inc(v_ws_1081_);
v___x_1082_ = l_isGoal(v_ws_1081_);
if (v___x_1082_ == 0)
{
uint8_t v___x_1083_; 
lean_inc(v_ws_1081_);
v___x_1083_ = l_collOK(v_c_1077_, v_ws_1081_);
if (v___x_1083_ == 0)
{
lean_dec(v_ws_1081_);
lean_dec(v_e_1080_);
lean_dec_ref(v_ih_1079_);
return v___x_1083_;
}
else
{
lean_object* v___x_1084_; uint8_t v___x_1085_; 
v___x_1084_ = l_kids(v_e_1080_, v_ws_1081_);
v___x_1085_ = l_anyK(v_ih_1079_, v___x_1084_);
return v___x_1085_;
}
}
else
{
lean_dec(v_ws_1081_);
lean_dec(v_e_1080_);
lean_dec_ref(v_ih_1079_);
return v___x_1082_;
}
}
}
LEAN_EXPORT lean_object* l_node___lam__0___boxed(lean_object* v_c_1086_, lean_object* v_x_1087_, lean_object* v_ih_1088_, lean_object* v_e_1089_, lean_object* v_ws_1090_){
_start:
{
uint8_t v_res_1091_; lean_object* v_r_1092_; 
v_res_1091_ = l_node___lam__0(v_c_1086_, v_x_1087_, v_ih_1088_, v_e_1089_, v_ws_1090_);
lean_dec(v_x_1087_);
lean_dec(v_c_1086_);
v_r_1092_ = lean_box(v_res_1091_);
return v_r_1092_;
}
}
LEAN_EXPORT uint8_t l_node___lam__1(lean_object* v_x_1093_, lean_object* v_ws_1094_){
_start:
{
uint8_t v___x_1095_; 
v___x_1095_ = l_isGoal(v_ws_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_node___lam__1___boxed(lean_object* v_x_1096_, lean_object* v_ws_1097_){
_start:
{
uint8_t v_res_1098_; lean_object* v_r_1099_; 
v_res_1098_ = l_node___lam__1(v_x_1096_, v_ws_1097_);
lean_dec(v_x_1096_);
v_r_1099_ = lean_box(v_res_1098_);
return v_r_1099_;
}
}
LEAN_EXPORT uint8_t l_node(lean_object* v_c_1101_, lean_object* v_k_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_){
_start:
{
lean_object* v_zero_1105_; uint8_t v_isZero_1106_; 
v_zero_1105_ = lean_unsigned_to_nat(0u);
v_isZero_1106_ = lean_nat_dec_eq(v_k_1102_, v_zero_1105_);
if (v_isZero_1106_ == 1)
{
uint8_t v___x_1107_; 
lean_dec(v_a_1103_);
lean_dec(v_c_1101_);
v___x_1107_ = l_isGoal(v_a_1104_);
return v___x_1107_;
}
else
{
lean_object* v___f_1108_; lean_object* v___f_1109_; lean_object* v_one_1110_; lean_object* v_n_1111_; lean_object* v___x_1112_; uint8_t v___x_1113_; 
lean_inc(v_c_1101_);
v___f_1108_ = lean_alloc_closure((void*)(l_node___lam__0___boxed), 5, 1);
lean_closure_set(v___f_1108_, 0, v_c_1101_);
v___f_1109_ = ((lean_object*)(l_node___closed__0));
v_one_1110_ = lean_unsigned_to_nat(1u);
v_n_1111_ = lean_nat_sub(v_k_1102_, v_one_1110_);
v___x_1112_ = l_nrecR___redArg(v___f_1109_, v___f_1108_, v_n_1111_);
v___x_1113_ = l_node___lam__0(v_c_1101_, v_n_1111_, v___x_1112_, v_a_1103_, v_a_1104_);
lean_dec(v_n_1111_);
lean_dec(v_c_1101_);
return v___x_1113_;
}
}
}
LEAN_EXPORT lean_object* l_node___boxed(lean_object* v_c_1114_, lean_object* v_k_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_){
_start:
{
uint8_t v_res_1118_; lean_object* v_r_1119_; 
v_res_1118_ = l_node(v_c_1114_, v_k_1115_, v_a_1116_, v_a_1117_);
lean_dec(v_k_1115_);
v_r_1119_ = lean_box(v_res_1118_);
return v_r_1119_;
}
}
LEAN_EXPORT uint8_t l_root(lean_object* v_c_1120_, lean_object* v_k_1121_, lean_object* v_e_1122_, lean_object* v_ws_1123_){
_start:
{
uint8_t v___x_1124_; 
lean_inc(v_ws_1123_);
v___x_1124_ = l_isGoal(v_ws_1123_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; uint8_t v___x_1127_; 
v___x_1125_ = lean_alloc_closure((void*)(l_node___boxed), 4, 2);
lean_closure_set(v___x_1125_, 0, v_c_1120_);
lean_closure_set(v___x_1125_, 1, v_k_1121_);
v___x_1126_ = l_kidsRoot(v_e_1122_, v_ws_1123_);
v___x_1127_ = l_anyK(v___x_1125_, v___x_1126_);
return v___x_1127_;
}
else
{
lean_dec(v_ws_1123_);
lean_dec(v_e_1122_);
lean_dec(v_k_1121_);
lean_dec(v_c_1120_);
return v___x_1124_;
}
}
}
LEAN_EXPORT lean_object* l_root___boxed(lean_object* v_c_1128_, lean_object* v_k_1129_, lean_object* v_e_1130_, lean_object* v_ws_1131_){
_start:
{
uint8_t v_res_1132_; lean_object* v_r_1133_; 
v_res_1132_ = l_root(v_c_1128_, v_k_1129_, v_e_1130_, v_ws_1131_);
v_r_1133_ = lean_box(v_res_1132_);
return v_r_1133_;
}
}
LEAN_EXPORT uint8_t l_cutFull(lean_object* v_ws_1134_){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v___x_1135_ = l_allM;
v___x_1136_ = l_cutN(v_ws_1134_);
v___x_1137_ = lean_obj_once(&l_hiM___closed__0, &l_hiM___closed__0_once, _init_l_hiM___closed__0);
v___x_1138_ = lean_nat_lor(v___x_1136_, v___x_1137_);
lean_dec(v___x_1136_);
v___x_1139_ = lean_nat_sub(v___x_1135_, v___x_1138_);
lean_dec(v___x_1138_);
v___x_1140_ = lean_unsigned_to_nat(0u);
v___x_1141_ = lean_nat_dec_eq(v___x_1139_, v___x_1140_);
lean_dec(v___x_1139_);
return v___x_1141_;
}
}
LEAN_EXPORT lean_object* l_cutFull___boxed(lean_object* v_ws_1142_){
_start:
{
uint8_t v_res_1143_; lean_object* v_r_1144_; 
v_res_1143_ = l_cutFull(v_ws_1142_);
v_r_1144_ = lean_box(v_res_1143_);
return v_r_1144_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00subl_spec__0(lean_object* v_head_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_){
_start:
{
if (lean_obj_tag(v_a_1146_) == 0)
{
lean_object* v___x_1148_; 
lean_dec(v_head_1145_);
v___x_1148_ = l_List_reverse___redArg(v_a_1147_);
return v___x_1148_;
}
else
{
lean_object* v_head_1149_; lean_object* v_tail_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1159_; 
v_head_1149_ = lean_ctor_get(v_a_1146_, 0);
v_tail_1150_ = lean_ctor_get(v_a_1146_, 1);
v_isSharedCheck_1159_ = !lean_is_exclusive(v_a_1146_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1152_ = v_a_1146_;
v_isShared_1153_ = v_isSharedCheck_1159_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_tail_1150_);
lean_inc(v_head_1149_);
lean_dec(v_a_1146_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1159_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v___x_1155_; 
lean_inc(v_head_1145_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 1, v_head_1149_);
lean_ctor_set(v___x_1152_, 0, v_head_1145_);
v___x_1155_ = v___x_1152_;
goto v_reusejp_1154_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_head_1145_);
lean_ctor_set(v_reuseFailAlloc_1158_, 1, v_head_1149_);
v___x_1155_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1154_;
}
v_reusejp_1154_:
{
lean_object* v___x_1156_; 
v___x_1156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1155_);
lean_ctor_set(v___x_1156_, 1, v_a_1147_);
v_a_1146_ = v_tail_1150_;
v_a_1147_ = v___x_1156_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_subl(lean_object* v_x_1160_){
_start:
{
if (lean_obj_tag(v_x_1160_) == 0)
{
lean_object* v___x_1161_; lean_object* v___x_1162_; 
v___x_1161_ = lean_box(0);
v___x_1162_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1162_, 0, v_x_1160_);
lean_ctor_set(v___x_1162_, 1, v___x_1161_);
return v___x_1162_;
}
else
{
lean_object* v_head_1163_; lean_object* v_tail_1164_; lean_object* v_r_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; 
v_head_1163_ = lean_ctor_get(v_x_1160_, 0);
lean_inc(v_head_1163_);
v_tail_1164_ = lean_ctor_get(v_x_1160_, 1);
lean_inc(v_tail_1164_);
lean_dec_ref_known(v_x_1160_, 2);
v_r_1165_ = l_subl(v_tail_1164_);
v___x_1166_ = lean_box(0);
lean_inc(v_r_1165_);
v___x_1167_ = l_List_mapTR_loop___at___00subl_spec__0(v_head_1163_, v_r_1165_, v___x_1166_);
v___x_1168_ = l_List_appendTR___redArg(v_r_1165_, v___x_1167_);
return v___x_1168_;
}
}
}
LEAN_EXPORT lean_object* l_kidsOf(lean_object* v_k_1169_, lean_object* v_rows_1170_){
_start:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; 
v___x_1171_ = lean_unsigned_to_nat(2u);
v___x_1172_ = lean_nat_add(v_k_1169_, v___x_1171_);
v___x_1173_ = l_List_lengthTR___redArg(v_rows_1170_);
v___x_1174_ = lean_nat_sub(v___x_1172_, v___x_1173_);
lean_dec(v___x_1173_);
lean_dec(v___x_1172_);
v___x_1175_ = l_kidsRoot(v___x_1174_, v_rows_1170_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_kidsOf___boxed(lean_object* v_k_1176_, lean_object* v_rows_1177_){
_start:
{
lean_object* v_res_1178_; 
v_res_1178_ = l_kidsOf(v_k_1176_, v_rows_1177_);
lean_dec(v_k_1176_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00readNats_spec__1(lean_object* v_a_1179_, lean_object* v_a_1180_){
_start:
{
if (lean_obj_tag(v_a_1179_) == 0)
{
lean_object* v___x_1181_; 
v___x_1181_ = l_List_reverse___redArg(v_a_1180_);
return v___x_1181_;
}
else
{
lean_object* v_head_1182_; lean_object* v_tail_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1195_; 
v_head_1182_ = lean_ctor_get(v_a_1179_, 0);
v_tail_1183_ = lean_ctor_get(v_a_1179_, 1);
v_isSharedCheck_1195_ = !lean_is_exclusive(v_a_1179_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1185_ = v_a_1179_;
v_isShared_1186_ = v_isSharedCheck_1195_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_tail_1183_);
lean_inc(v_head_1182_);
lean_dec(v_a_1179_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1195_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1187_ = lean_unsigned_to_nat(0u);
v___x_1188_ = lean_string_utf8_byte_size(v_head_1182_);
v___x_1189_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1189_, 0, v_head_1182_);
lean_ctor_set(v___x_1189_, 1, v___x_1187_);
lean_ctor_set(v___x_1189_, 2, v___x_1188_);
v___x_1190_ = l_String_Slice_toNat_x21(v___x_1189_);
lean_dec_ref_known(v___x_1189_, 3);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v_a_1180_);
lean_ctor_set(v___x_1185_, 0, v___x_1190_);
v___x_1192_ = v___x_1185_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v_a_1180_);
v___x_1192_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
v_a_1179_ = v_tail_1183_;
v_a_1180_ = v___x_1192_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg(lean_object* v_s_1196_, lean_object* v_replacement_1197_, lean_object* v_a_1198_, lean_object* v_b_1199_){
_start:
{
lean_object* v_it_1201_; lean_object* v_startPos_1202_; lean_object* v_endPos_1203_; lean_object* v_it_1212_; 
switch(lean_obj_tag(v_a_1198_))
{
case 0:
{
lean_object* v_pos_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1230_; 
v_pos_1218_ = lean_ctor_get(v_a_1198_, 0);
v_isSharedCheck_1230_ = !lean_is_exclusive(v_a_1198_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1220_ = v_a_1198_;
v_isShared_1221_ = v_isSharedCheck_1230_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_pos_1218_);
lean_dec(v_a_1198_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1230_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v_startInclusive_1222_; lean_object* v_endExclusive_1223_; lean_object* v___x_1224_; uint8_t v_decide_1225_; 
v_startInclusive_1222_ = lean_ctor_get(v_s_1196_, 1);
v_endExclusive_1223_ = lean_ctor_get(v_s_1196_, 2);
v___x_1224_ = lean_nat_sub(v_endExclusive_1223_, v_startInclusive_1222_);
v_decide_1225_ = lean_nat_dec_eq(v_pos_1218_, v___x_1224_);
lean_dec(v___x_1224_);
if (v_decide_1225_ == 0)
{
lean_object* v___x_1227_; 
if (v_isShared_1221_ == 0)
{
lean_ctor_set_tag(v___x_1220_, 1);
v___x_1227_ = v___x_1220_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_pos_1218_);
v___x_1227_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
v_it_1212_ = v___x_1227_;
goto v___jp_1211_;
}
}
else
{
lean_object* v___x_1229_; 
lean_del_object(v___x_1220_);
lean_dec(v_pos_1218_);
v___x_1229_ = lean_box(3);
v_it_1212_ = v___x_1229_;
goto v___jp_1211_;
}
}
}
case 1:
{
lean_object* v_pos_1231_; lean_object* v___x_1233_; uint8_t v_isShared_1234_; uint8_t v_isSharedCheck_1243_; 
v_pos_1231_ = lean_ctor_get(v_a_1198_, 0);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_a_1198_);
if (v_isSharedCheck_1243_ == 0)
{
v___x_1233_ = v_a_1198_;
v_isShared_1234_ = v_isSharedCheck_1243_;
goto v_resetjp_1232_;
}
else
{
lean_inc(v_pos_1231_);
lean_dec(v_a_1198_);
v___x_1233_ = lean_box(0);
v_isShared_1234_ = v_isSharedCheck_1243_;
goto v_resetjp_1232_;
}
v_resetjp_1232_:
{
lean_object* v_str_1235_; lean_object* v_startInclusive_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1241_; 
v_str_1235_ = lean_ctor_get(v_s_1196_, 0);
v_startInclusive_1236_ = lean_ctor_get(v_s_1196_, 1);
v___x_1237_ = lean_nat_add(v_startInclusive_1236_, v_pos_1231_);
v___x_1238_ = lean_string_utf8_next_fast(v_str_1235_, v___x_1237_);
lean_dec(v___x_1237_);
v___x_1239_ = lean_nat_sub(v___x_1238_, v_startInclusive_1236_);
lean_inc(v___x_1239_);
if (v_isShared_1234_ == 0)
{
lean_ctor_set_tag(v___x_1233_, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1239_);
v___x_1241_ = v___x_1233_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v___x_1239_);
v___x_1241_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
v_it_1201_ = v___x_1241_;
v_startPos_1202_ = v_pos_1231_;
v_endPos_1203_ = v___x_1239_;
goto v___jp_1200_;
}
}
}
case 2:
{
lean_object* v_needle_1244_; lean_object* v_table_1245_; lean_object* v_stackPos_1246_; lean_object* v_needlePos_1247_; lean_object* v___x_1249_; uint8_t v_isShared_1250_; uint8_t v_isSharedCheck_1308_; 
v_needle_1244_ = lean_ctor_get(v_a_1198_, 0);
v_table_1245_ = lean_ctor_get(v_a_1198_, 1);
v_stackPos_1246_ = lean_ctor_get(v_a_1198_, 2);
v_needlePos_1247_ = lean_ctor_get(v_a_1198_, 3);
v_isSharedCheck_1308_ = !lean_is_exclusive(v_a_1198_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1249_ = v_a_1198_;
v_isShared_1250_ = v_isSharedCheck_1308_;
goto v_resetjp_1248_;
}
else
{
lean_inc(v_needlePos_1247_);
lean_inc(v_stackPos_1246_);
lean_inc(v_table_1245_);
lean_inc(v_needle_1244_);
lean_dec(v_a_1198_);
v___x_1249_ = lean_box(0);
v_isShared_1250_ = v_isSharedCheck_1308_;
goto v_resetjp_1248_;
}
v_resetjp_1248_:
{
lean_object* v_str_1251_; lean_object* v_startInclusive_1252_; lean_object* v_endExclusive_1253_; lean_object* v_str_1254_; lean_object* v_startInclusive_1255_; lean_object* v_endExclusive_1256_; lean_object* v_basePos_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v_str_1251_ = lean_ctor_get(v_needle_1244_, 0);
v_startInclusive_1252_ = lean_ctor_get(v_needle_1244_, 1);
v_endExclusive_1253_ = lean_ctor_get(v_needle_1244_, 2);
v_str_1254_ = lean_ctor_get(v_s_1196_, 0);
v_startInclusive_1255_ = lean_ctor_get(v_s_1196_, 1);
v_endExclusive_1256_ = lean_ctor_get(v_s_1196_, 2);
v_basePos_1257_ = lean_nat_sub(v_stackPos_1246_, v_needlePos_1247_);
v___x_1258_ = lean_nat_sub(v_endExclusive_1253_, v_startInclusive_1252_);
v___x_1259_ = lean_nat_add(v_basePos_1257_, v___x_1258_);
v___x_1260_ = lean_nat_sub(v_endExclusive_1256_, v_startInclusive_1255_);
v___x_1261_ = lean_nat_dec_le(v___x_1259_, v___x_1260_);
lean_dec(v___x_1259_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v___x_1264_; 
lean_dec(v___x_1258_);
lean_del_object(v___x_1249_);
lean_dec(v_needlePos_1247_);
lean_dec(v_stackPos_1246_);
lean_dec_ref(v_table_1245_);
lean_dec_ref(v_needle_1244_);
v___x_1262_ = lean_unsigned_to_nat(1u);
v___x_1263_ = lean_nat_add(v_basePos_1257_, v___x_1262_);
v___x_1264_ = lean_nat_dec_le(v___x_1263_, v___x_1260_);
lean_dec(v___x_1263_);
if (v___x_1264_ == 0)
{
lean_dec(v___x_1260_);
lean_dec(v_basePos_1257_);
lean_dec_ref(v_s_1196_);
return v_b_1199_;
}
else
{
lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1265_ = l_String_Slice_pos_x21(v_s_1196_, v_basePos_1257_);
lean_dec(v_basePos_1257_);
v___x_1266_ = lean_box(3);
v_it_1201_ = v___x_1266_;
v_startPos_1202_ = v___x_1265_;
v_endPos_1203_ = v___x_1260_;
goto v___jp_1200_;
}
}
else
{
lean_object* v___x_1267_; uint8_t v_stackByte_1268_; lean_object* v___x_1269_; uint8_t v_patByte_1270_; uint8_t v___x_1271_; 
lean_dec(v___x_1260_);
v___x_1267_ = lean_nat_add(v_startInclusive_1255_, v_stackPos_1246_);
v_stackByte_1268_ = lean_string_get_byte_fast(v_str_1254_, v___x_1267_);
v___x_1269_ = lean_nat_add(v_startInclusive_1252_, v_needlePos_1247_);
v_patByte_1270_ = lean_string_get_byte_fast(v_str_1251_, v___x_1269_);
v___x_1271_ = lean_uint8_dec_eq(v_stackByte_1268_, v_patByte_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; uint8_t v_decide_1273_; 
lean_dec(v___x_1258_);
v___x_1272_ = lean_unsigned_to_nat(0u);
v_decide_1273_ = lean_nat_dec_eq(v_needlePos_1247_, v___x_1272_);
if (v_decide_1273_ == 0)
{
lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v_newNeedlePos_1276_; uint8_t v___x_1277_; 
v___x_1274_ = lean_unsigned_to_nat(1u);
v___x_1275_ = lean_nat_sub(v_needlePos_1247_, v___x_1274_);
lean_dec(v_needlePos_1247_);
v_newNeedlePos_1276_ = lean_array_fget_borrowed(v_table_1245_, v___x_1275_);
lean_dec(v___x_1275_);
v___x_1277_ = lean_nat_dec_eq(v_newNeedlePos_1276_, v___x_1272_);
if (v___x_1277_ == 0)
{
lean_object* v_oldBasePos_1278_; lean_object* v___x_1279_; lean_object* v_newBasePos_1280_; lean_object* v___x_1282_; 
lean_inc(v_newNeedlePos_1276_);
v_oldBasePos_1278_ = l_String_Slice_pos_x21(v_s_1196_, v_basePos_1257_);
lean_dec(v_basePos_1257_);
v___x_1279_ = lean_nat_sub(v_stackPos_1246_, v_newNeedlePos_1276_);
v_newBasePos_1280_ = l_String_Slice_pos_x21(v_s_1196_, v___x_1279_);
lean_dec(v___x_1279_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 3, v_newNeedlePos_1276_);
v___x_1282_ = v___x_1249_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1283_; 
v_reuseFailAlloc_1283_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1283_, 0, v_needle_1244_);
lean_ctor_set(v_reuseFailAlloc_1283_, 1, v_table_1245_);
lean_ctor_set(v_reuseFailAlloc_1283_, 2, v_stackPos_1246_);
lean_ctor_set(v_reuseFailAlloc_1283_, 3, v_newNeedlePos_1276_);
v___x_1282_ = v_reuseFailAlloc_1283_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
v_it_1201_ = v___x_1282_;
v_startPos_1202_ = v_oldBasePos_1278_;
v_endPos_1203_ = v_newBasePos_1280_;
goto v___jp_1200_;
}
}
else
{
lean_object* v_basePos_1284_; lean_object* v_nextStackPos_1285_; lean_object* v___x_1287_; 
v_basePos_1284_ = l_String_Slice_pos_x21(v_s_1196_, v_basePos_1257_);
lean_dec(v_basePos_1257_);
v_nextStackPos_1285_ = l_String_Slice_posGE___redArg(v_s_1196_, v_stackPos_1246_);
lean_inc(v_nextStackPos_1285_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 3, v___x_1272_);
lean_ctor_set(v___x_1249_, 2, v_nextStackPos_1285_);
v___x_1287_ = v___x_1249_;
goto v_reusejp_1286_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v_needle_1244_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_table_1245_);
lean_ctor_set(v_reuseFailAlloc_1288_, 2, v_nextStackPos_1285_);
lean_ctor_set(v_reuseFailAlloc_1288_, 3, v___x_1272_);
v___x_1287_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1286_;
}
v_reusejp_1286_:
{
v_it_1201_ = v___x_1287_;
v_startPos_1202_ = v_basePos_1284_;
v_endPos_1203_ = v_nextStackPos_1285_;
goto v___jp_1200_;
}
}
}
else
{
lean_object* v_basePos_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v_nextStackPos_1292_; lean_object* v___x_1294_; 
lean_dec(v_basePos_1257_);
lean_dec(v_needlePos_1247_);
v_basePos_1289_ = l_String_Slice_pos_x21(v_s_1196_, v_stackPos_1246_);
v___x_1290_ = lean_unsigned_to_nat(1u);
v___x_1291_ = lean_nat_add(v_stackPos_1246_, v___x_1290_);
lean_dec(v_stackPos_1246_);
v_nextStackPos_1292_ = l_String_Slice_posGE___redArg(v_s_1196_, v___x_1291_);
lean_inc(v_nextStackPos_1292_);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 3, v___x_1272_);
lean_ctor_set(v___x_1249_, 2, v_nextStackPos_1292_);
v___x_1294_ = v___x_1249_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v_needle_1244_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v_table_1245_);
lean_ctor_set(v_reuseFailAlloc_1295_, 2, v_nextStackPos_1292_);
lean_ctor_set(v_reuseFailAlloc_1295_, 3, v___x_1272_);
v___x_1294_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
v_it_1201_ = v___x_1294_;
v_startPos_1202_ = v_basePos_1289_;
v_endPos_1203_ = v_nextStackPos_1292_;
goto v___jp_1200_;
}
}
}
else
{
lean_object* v___x_1296_; lean_object* v_nextStackPos_1297_; lean_object* v_nextNeedlePos_1298_; uint8_t v_decide_1299_; 
lean_dec(v_basePos_1257_);
v___x_1296_ = lean_unsigned_to_nat(1u);
v_nextStackPos_1297_ = lean_nat_add(v_stackPos_1246_, v___x_1296_);
lean_dec(v_stackPos_1246_);
v_nextNeedlePos_1298_ = lean_nat_add(v_needlePos_1247_, v___x_1296_);
lean_dec(v_needlePos_1247_);
v_decide_1299_ = lean_nat_dec_eq(v_nextNeedlePos_1298_, v___x_1258_);
lean_dec(v___x_1258_);
if (v_decide_1299_ == 0)
{
lean_object* v___x_1301_; 
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 3, v_nextNeedlePos_1298_);
lean_ctor_set(v___x_1249_, 2, v_nextStackPos_1297_);
v___x_1301_ = v___x_1249_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v_needle_1244_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_table_1245_);
lean_ctor_set(v_reuseFailAlloc_1303_, 2, v_nextStackPos_1297_);
lean_ctor_set(v_reuseFailAlloc_1303_, 3, v_nextNeedlePos_1298_);
v___x_1301_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
v_a_1198_ = v___x_1301_;
goto _start;
}
}
else
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
lean_dec(v_nextNeedlePos_1298_);
v___x_1304_ = lean_unsigned_to_nat(0u);
if (v_isShared_1250_ == 0)
{
lean_ctor_set(v___x_1249_, 3, v___x_1304_);
lean_ctor_set(v___x_1249_, 2, v_nextStackPos_1297_);
v___x_1306_ = v___x_1249_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v_needle_1244_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_table_1245_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_nextStackPos_1297_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v___x_1304_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
v_it_1212_ = v___x_1306_;
goto v___jp_1211_;
}
}
}
}
}
}
default: 
{
lean_dec_ref(v_s_1196_);
return v_b_1199_;
}
}
v___jp_1200_:
{
lean_object* v___x_1204_; lean_object* v_str_1205_; lean_object* v_startInclusive_1206_; lean_object* v_endExclusive_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
lean_inc_ref(v_s_1196_);
v___x_1204_ = l_String_Slice_slice_x21(v_s_1196_, v_startPos_1202_, v_endPos_1203_);
lean_dec(v_endPos_1203_);
lean_dec(v_startPos_1202_);
v_str_1205_ = lean_ctor_get(v___x_1204_, 0);
lean_inc_ref(v_str_1205_);
v_startInclusive_1206_ = lean_ctor_get(v___x_1204_, 1);
lean_inc(v_startInclusive_1206_);
v_endExclusive_1207_ = lean_ctor_get(v___x_1204_, 2);
lean_inc(v_endExclusive_1207_);
lean_dec_ref(v___x_1204_);
v___x_1208_ = lean_string_utf8_extract_fast(v_str_1205_, v_startInclusive_1206_, v_endExclusive_1207_);
lean_dec(v_endExclusive_1207_);
lean_dec(v_startInclusive_1206_);
lean_dec_ref(v_str_1205_);
v___x_1209_ = lean_string_append(v_b_1199_, v___x_1208_);
lean_dec_ref(v___x_1208_);
v_a_1198_ = v_it_1201_;
v_b_1199_ = v___x_1209_;
goto _start;
}
v___jp_1211_:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; 
v___x_1213_ = lean_unsigned_to_nat(0u);
v___x_1214_ = lean_string_utf8_byte_size(v_replacement_1197_);
v___x_1215_ = lean_string_utf8_extract_fast(v_replacement_1197_, v___x_1213_, v___x_1214_);
v___x_1216_ = lean_string_append(v_b_1199_, v___x_1215_);
lean_dec_ref(v___x_1215_);
v_a_1198_ = v_it_1212_;
v_b_1199_ = v___x_1216_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg___boxed(lean_object* v_s_1309_, lean_object* v_replacement_1310_, lean_object* v_a_1311_, lean_object* v_b_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg(v_s_1309_, v_replacement_1310_, v_a_1311_, v_b_1312_);
lean_dec_ref(v_replacement_1310_);
return v_res_1313_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = ((lean_object*)(l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__2));
v___x_1321_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_1320_);
return v___x_1321_;
}
}
static lean_object* _init_l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1322_ = lean_unsigned_to_nat(0u);
v___x_1323_ = lean_obj_once(&l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__3, &l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__3_once, _init_l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__3);
v___x_1324_ = ((lean_object*)(l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__2));
v___x_1325_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_1325_, 0, v___x_1324_);
lean_ctor_set(v___x_1325_, 1, v___x_1323_);
lean_ctor_set(v___x_1325_, 2, v___x_1322_);
lean_ctor_set(v___x_1325_, 3, v___x_1322_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg(lean_object* v_s_1326_, lean_object* v_replacement_1327_){
_start:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v___x_1328_ = ((lean_object*)(l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__1));
v___x_1329_ = lean_obj_once(&l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__4, &l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__4_once, _init_l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__4);
v___x_1330_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg(v_s_1326_, v_replacement_1327_, v___x_1329_, v___x_1328_);
return v___x_1330_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2___redArg___boxed(lean_object* v_s_1331_, lean_object* v_replacement_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l_String_Slice_replace___at___00readNats_spec__2___redArg(v_s_1331_, v_replacement_1332_);
lean_dec_ref(v_replacement_1332_);
return v_res_1333_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00readNats_spec__0(lean_object* v_a_1334_, lean_object* v_a_1335_){
_start:
{
if (lean_obj_tag(v_a_1334_) == 0)
{
lean_object* v___x_1336_; 
v___x_1336_ = l_List_reverse___redArg(v_a_1335_);
return v___x_1336_;
}
else
{
lean_object* v_head_1337_; lean_object* v_tail_1338_; lean_object* v___x_1340_; uint8_t v_isShared_1341_; uint8_t v_isSharedCheck_1349_; 
v_head_1337_ = lean_ctor_get(v_a_1334_, 0);
v_tail_1338_ = lean_ctor_get(v_a_1334_, 1);
v_isSharedCheck_1349_ = !lean_is_exclusive(v_a_1334_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1340_ = v_a_1334_;
v_isShared_1341_ = v_isSharedCheck_1349_;
goto v_resetjp_1339_;
}
else
{
lean_inc(v_tail_1338_);
lean_inc(v_head_1337_);
lean_dec(v_a_1334_);
v___x_1340_ = lean_box(0);
v_isShared_1341_ = v_isSharedCheck_1349_;
goto v_resetjp_1339_;
}
v_resetjp_1339_:
{
lean_object* v___x_1342_; uint8_t v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__1));
v___x_1343_ = lean_string_dec_eq(v_head_1337_, v___x_1342_);
if (v___x_1343_ == 0)
{
lean_object* v___x_1345_; 
if (v_isShared_1341_ == 0)
{
lean_ctor_set(v___x_1340_, 1, v_a_1335_);
v___x_1345_ = v___x_1340_;
goto v_reusejp_1344_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_head_1337_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_a_1335_);
v___x_1345_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1344_;
}
v_reusejp_1344_:
{
v_a_1334_ = v_tail_1338_;
v_a_1335_ = v___x_1345_;
goto _start;
}
}
else
{
lean_del_object(v___x_1340_);
lean_dec(v_head_1337_);
v_a_1334_ = v_tail_1338_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_readNats(lean_object* v_i_1351_){
_start:
{
lean_object* v_getLine_1353_; lean_object* v___x_1354_; 
v_getLine_1353_ = lean_ctor_get(v_i_1351_, 3);
lean_inc_ref(v_getLine_1353_);
lean_dec_ref(v_i_1351_);
v___x_1354_ = lean_apply_1(v_getLine_1353_, lean_box(0));
if (lean_obj_tag(v___x_1354_) == 0)
{
lean_object* v_a_1355_; lean_object* v___x_1357_; uint8_t v_isShared_1358_; uint8_t v_isSharedCheck_1372_; 
v_a_1355_ = lean_ctor_get(v___x_1354_, 0);
v_isSharedCheck_1372_ = !lean_is_exclusive(v___x_1354_);
if (v_isSharedCheck_1372_ == 0)
{
v___x_1357_ = v___x_1354_;
v_isShared_1358_ = v_isSharedCheck_1372_;
goto v_resetjp_1356_;
}
else
{
lean_inc(v_a_1355_);
lean_dec(v___x_1354_);
v___x_1357_ = lean_box(0);
v_isShared_1358_ = v_isSharedCheck_1372_;
goto v_resetjp_1356_;
}
v_resetjp_1356_:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1370_; 
v___x_1359_ = ((lean_object*)(l_String_Slice_replace___at___00readNats_spec__2___redArg___closed__1));
v___x_1360_ = lean_unsigned_to_nat(0u);
v___x_1361_ = lean_string_utf8_byte_size(v_a_1355_);
v___x_1362_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1362_, 0, v_a_1355_);
lean_ctor_set(v___x_1362_, 1, v___x_1360_);
lean_ctor_set(v___x_1362_, 2, v___x_1361_);
v___x_1363_ = l_String_Slice_replace___at___00readNats_spec__2___redArg(v___x_1362_, v___x_1359_);
v___x_1364_ = ((lean_object*)(l_readNats___closed__0));
v___x_1365_ = lean_box(0);
v___x_1366_ = l_String_splitOnAux(v___x_1363_, v___x_1364_, v___x_1360_, v___x_1360_, v___x_1360_, v___x_1365_);
lean_dec_ref(v___x_1363_);
v___x_1367_ = l_List_filterTR_loop___at___00readNats_spec__0(v___x_1366_, v___x_1365_);
v___x_1368_ = l_List_mapTR_loop___at___00readNats_spec__1(v___x_1367_, v___x_1365_);
if (v_isShared_1358_ == 0)
{
lean_ctor_set(v___x_1357_, 0, v___x_1368_);
v___x_1370_ = v___x_1357_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v___x_1368_);
v___x_1370_ = v_reuseFailAlloc_1371_;
goto v_reusejp_1369_;
}
v_reusejp_1369_:
{
return v___x_1370_;
}
}
}
else
{
lean_object* v_a_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1380_; 
v_a_1373_ = lean_ctor_get(v___x_1354_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v___x_1354_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1375_ = v___x_1354_;
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_a_1373_);
lean_dec(v___x_1354_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1380_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v___x_1378_; 
if (v_isShared_1376_ == 0)
{
v___x_1378_ = v___x_1375_;
goto v_reusejp_1377_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v_a_1373_);
v___x_1378_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1377_;
}
v_reusejp_1377_:
{
return v___x_1378_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_readNats___boxed(lean_object* v_i_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_readNats(v_i_1381_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2(lean_object* v_s_1384_, lean_object* v_pattern_1385_, lean_object* v_replacement_1386_){
_start:
{
lean_object* v___x_1387_; 
v___x_1387_ = l_String_Slice_replace___at___00readNats_spec__2___redArg(v_s_1384_, v_replacement_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_replace___at___00readNats_spec__2___boxed(lean_object* v_s_1388_, lean_object* v_pattern_1389_, lean_object* v_replacement_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_String_Slice_replace___at___00readNats_spec__2(v_s_1388_, v_pattern_1389_, v_replacement_1390_);
lean_dec_ref(v_replacement_1390_);
lean_dec_ref(v_pattern_1389_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2(lean_object* v_s_1392_, lean_object* v_replacement_1393_, lean_object* v_inst_1394_, lean_object* v_R_1395_, lean_object* v_a_1396_, lean_object* v_b_1397_, lean_object* v_c_1398_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___redArg(v_s_1392_, v_replacement_1393_, v_a_1396_, v_b_1397_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2___boxed(lean_object* v_s_1400_, lean_object* v_replacement_1401_, lean_object* v_inst_1402_, lean_object* v_R_1403_, lean_object* v_a_1404_, lean_object* v_b_1405_, lean_object* v_c_1406_){
_start:
{
lean_object* v_res_1407_; 
v_res_1407_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_replace___at___00readNats_spec__2_spec__2(v_s_1400_, v_replacement_1401_, v_inst_1402_, v_R_1403_, v_a_1404_, v_b_1405_, v_c_1406_);
lean_dec_ref(v_replacement_1401_);
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v___y_1411_, lean_object* v_val_1412_, lean_object* v___x_1413_, lean_object* v_as_x27_1414_, lean_object* v_b_1415_){
_start:
{
if (lean_obj_tag(v_as_x27_1414_) == 0)
{
lean_object* v___x_1417_; 
lean_dec_ref(v___x_1413_);
lean_dec_ref(v_val_1412_);
lean_dec(v___y_1411_);
v___x_1417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1417_, 0, v_b_1415_);
return v___x_1417_;
}
else
{
lean_object* v_head_1418_; lean_object* v_tail_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; uint8_t v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___y_1433_; 
v_head_1418_ = lean_ctor_get(v_as_x27_1414_, 0);
v_tail_1419_ = lean_ctor_get(v_as_x27_1414_, 1);
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = lean_io_mono_nanos_now();
lean_inc(v___y_1411_);
v___x_1422_ = lean_alloc_closure((void*)(l_node___boxed), 4, 2);
lean_closure_set(v___x_1422_, 0, v___x_1420_);
lean_closure_set(v___x_1422_, 1, v___y_1411_);
v___x_1423_ = lean_box(0);
lean_inc(v_head_1418_);
v___x_1424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1424_, 0, v_head_1418_);
lean_ctor_set(v___x_1424_, 1, v___x_1423_);
v___x_1425_ = l_anyK(v___x_1422_, v___x_1424_);
v___x_1426_ = lean_io_mono_nanos_now();
v___x_1427_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0));
lean_inc(v_b_1415_);
v___x_1428_ = l_Nat_reprFast(v_b_1415_);
v___x_1429_ = lean_string_append(v___x_1427_, v___x_1428_);
lean_dec_ref(v___x_1428_);
v___x_1430_ = ((lean_object*)(l_readNats___closed__0));
v___x_1431_ = lean_string_append(v___x_1429_, v___x_1430_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1462_; 
v___x_1462_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___y_1433_ = v___x_1462_;
goto v___jp_1432_;
}
else
{
lean_object* v___x_1463_; 
v___x_1463_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2));
v___y_1433_ = v___x_1463_;
goto v___jp_1432_;
}
v___jp_1432_:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1434_ = lean_string_append(v___x_1431_, v___y_1433_);
v___x_1435_ = lean_string_append(v___x_1434_, v___x_1430_);
v___x_1436_ = lean_nat_sub(v___x_1426_, v___x_1421_);
lean_dec(v___x_1421_);
lean_dec(v___x_1426_);
v___x_1437_ = lean_unsigned_to_nat(1000u);
v___x_1438_ = lean_nat_div(v___x_1436_, v___x_1437_);
lean_dec(v___x_1436_);
v___x_1439_ = l_Nat_reprFast(v___x_1438_);
v___x_1440_ = lean_string_append(v___x_1435_, v___x_1439_);
lean_dec_ref(v___x_1439_);
lean_inc_ref(v_val_1412_);
v___x_1441_ = l_IO_FS_Stream_putStrLn(v_val_1412_, v___x_1440_);
if (lean_obj_tag(v___x_1441_) == 0)
{
lean_object* v___x_1442_; 
lean_dec_ref_known(v___x_1441_, 1);
lean_inc_ref(v___x_1413_);
v___x_1442_ = lean_apply_1(v___x_1413_, lean_box(0));
if (lean_obj_tag(v___x_1442_) == 0)
{
lean_object* v___x_1443_; lean_object* v___x_1444_; 
lean_dec_ref_known(v___x_1442_, 1);
v___x_1443_ = lean_unsigned_to_nat(1u);
v___x_1444_ = lean_nat_add(v_b_1415_, v___x_1443_);
lean_dec(v_b_1415_);
v_as_x27_1414_ = v_tail_1419_;
v_b_1415_ = v___x_1444_;
goto _start;
}
else
{
lean_object* v_a_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1453_; 
lean_dec(v_b_1415_);
lean_dec_ref(v___x_1413_);
lean_dec_ref(v_val_1412_);
lean_dec(v___y_1411_);
v_a_1446_ = lean_ctor_get(v___x_1442_, 0);
v_isSharedCheck_1453_ = !lean_is_exclusive(v___x_1442_);
if (v_isSharedCheck_1453_ == 0)
{
v___x_1448_ = v___x_1442_;
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_a_1446_);
lean_dec(v___x_1442_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1453_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v___x_1451_; 
if (v_isShared_1449_ == 0)
{
v___x_1451_ = v___x_1448_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1452_; 
v_reuseFailAlloc_1452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1452_, 0, v_a_1446_);
v___x_1451_ = v_reuseFailAlloc_1452_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
return v___x_1451_;
}
}
}
}
else
{
lean_object* v_a_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1461_; 
lean_dec(v_b_1415_);
lean_dec_ref(v___x_1413_);
lean_dec_ref(v_val_1412_);
lean_dec(v___y_1411_);
v_a_1454_ = lean_ctor_get(v___x_1441_, 0);
v_isSharedCheck_1461_ = !lean_is_exclusive(v___x_1441_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1456_ = v___x_1441_;
v_isShared_1457_ = v_isSharedCheck_1461_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_a_1454_);
lean_dec(v___x_1441_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1461_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v___x_1459_; 
if (v_isShared_1457_ == 0)
{
v___x_1459_ = v___x_1456_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1460_; 
v_reuseFailAlloc_1460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1460_, 0, v_a_1454_);
v___x_1459_ = v_reuseFailAlloc_1460_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
return v___x_1459_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object* v___y_1464_, lean_object* v_val_1465_, lean_object* v___x_1466_, lean_object* v_as_x27_1467_, lean_object* v_b_1468_, lean_object* v___y_1469_){
_start:
{
lean_object* v_res_1470_; 
v_res_1470_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v___y_1464_, v_val_1465_, v___x_1466_, v_as_x27_1467_, v_b_1468_);
lean_dec(v_as_x27_1467_);
return v_res_1470_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00main_spec__0(lean_object* v_x_1471_, lean_object* v_x_1472_){
_start:
{
if (lean_obj_tag(v_x_1471_) == 0)
{
if (lean_obj_tag(v_x_1472_) == 0)
{
uint8_t v___x_1473_; 
v___x_1473_ = 1;
return v___x_1473_;
}
else
{
uint8_t v___x_1474_; 
v___x_1474_ = 0;
return v___x_1474_;
}
}
else
{
if (lean_obj_tag(v_x_1472_) == 0)
{
uint8_t v___x_1475_; 
v___x_1475_ = 0;
return v___x_1475_;
}
else
{
lean_object* v_head_1476_; lean_object* v_tail_1477_; lean_object* v_head_1478_; lean_object* v_tail_1479_; uint8_t v___x_1480_; 
v_head_1476_ = lean_ctor_get(v_x_1471_, 0);
v_tail_1477_ = lean_ctor_get(v_x_1471_, 1);
v_head_1478_ = lean_ctor_get(v_x_1472_, 0);
v_tail_1479_ = lean_ctor_get(v_x_1472_, 1);
v___x_1480_ = lean_nat_dec_eq(v_head_1476_, v_head_1478_);
if (v___x_1480_ == 0)
{
return v___x_1480_;
}
else
{
v_x_1471_ = v_tail_1477_;
v_x_1472_ = v_tail_1479_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00main_spec__0___boxed(lean_object* v_x_1482_, lean_object* v_x_1483_){
_start:
{
uint8_t v_res_1484_; lean_object* v_r_1485_; 
v_res_1484_ = l_List_beq___at___00main_spec__0(v_x_1482_, v_x_1483_);
lean_dec(v_x_1483_);
lean_dec(v_x_1482_);
v_r_1485_ = lean_box(v_res_1484_);
return v_r_1485_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00main_spec__1(lean_object* v___y_1486_, lean_object* v_a_1487_, lean_object* v_x_1488_){
_start:
{
if (lean_obj_tag(v_x_1488_) == 0)
{
uint8_t v___x_1489_; 
v___x_1489_ = 1;
return v___x_1489_;
}
else
{
lean_object* v_head_1490_; lean_object* v_tail_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; uint8_t v___x_1495_; 
v_head_1490_ = lean_ctor_get(v_x_1488_, 0);
lean_inc(v_head_1490_);
v_tail_1491_ = lean_ctor_get(v_x_1488_, 1);
lean_inc(v_tail_1491_);
lean_dec_ref_known(v_x_1488_, 2);
v___x_1492_ = l_List_lengthTR___redArg(v_head_1490_);
v___x_1493_ = lean_unsigned_to_nat(2u);
v___x_1494_ = lean_nat_add(v___y_1486_, v___x_1493_);
v___x_1495_ = lean_nat_dec_le(v___x_1492_, v___x_1494_);
lean_dec(v___x_1494_);
lean_dec(v___x_1492_);
if (v___x_1495_ == 0)
{
lean_dec(v_head_1490_);
v_x_1488_ = v_tail_1491_;
goto _start;
}
else
{
uint8_t v___x_1497_; 
lean_inc(v_head_1490_);
v___x_1497_ = l_cutFull(v_head_1490_);
if (v___x_1497_ == 0)
{
lean_dec(v_head_1490_);
v_x_1488_ = v_tail_1491_;
goto _start;
}
else
{
uint8_t v___x_1499_; 
v___x_1499_ = l_List_beq___at___00main_spec__0(v_head_1490_, v_a_1487_);
lean_dec(v_head_1490_);
if (v___x_1499_ == 0)
{
lean_dec(v_tail_1491_);
return v___x_1499_;
}
else
{
v_x_1488_ = v_tail_1491_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00main_spec__1___boxed(lean_object* v___y_1501_, lean_object* v_a_1502_, lean_object* v_x_1503_){
_start:
{
uint8_t v_res_1504_; lean_object* v_r_1505_; 
v_res_1504_ = l_List_all___at___00main_spec__1(v___y_1501_, v_a_1502_, v_x_1503_);
lean_dec(v_a_1502_);
lean_dec(v___y_1501_);
v_r_1505_ = lean_box(v_res_1504_);
return v_r_1505_;
}
}
LEAN_EXPORT lean_object* _lean_main(){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v___x_1511_ = lean_get_stdin();
v___x_1512_ = lean_get_stdout();
lean_inc_ref(v___x_1511_);
v___x_1513_ = l_readNats(v___x_1511_);
if (lean_obj_tag(v___x_1513_) == 0)
{
lean_object* v_a_1514_; lean_object* v___x_1515_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1573_; 
v_a_1514_ = lean_ctor_get(v___x_1513_, 0);
lean_inc(v_a_1514_);
lean_dec_ref_known(v___x_1513_, 1);
v___x_1515_ = lean_unsigned_to_nat(0u);
if (lean_obj_tag(v_a_1514_) == 0)
{
v___y_1573_ = v___x_1515_;
goto v___jp_1572_;
}
else
{
lean_object* v_head_1589_; 
v_head_1589_ = lean_ctor_get(v_a_1514_, 0);
lean_inc(v_head_1589_);
lean_dec_ref_known(v_a_1514_, 2);
v___y_1573_ = v_head_1589_;
goto v___jp_1572_;
}
v___jp_1516_:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = lean_string_append(v___y_1517_, v___y_1520_);
lean_inc_ref(v___x_1512_);
v___x_1522_ = l_IO_FS_Stream_putStrLn(v___x_1512_, v___x_1521_);
if (lean_obj_tag(v___x_1522_) == 0)
{
lean_object* v_flush_1523_; lean_object* v___x_1524_; 
lean_dec_ref_known(v___x_1522_, 1);
v_flush_1523_ = lean_ctor_get(v___x_1512_, 0);
lean_inc_ref_n(v_flush_1523_, 2);
v___x_1524_ = lean_apply_1(v_flush_1523_, lean_box(0));
if (lean_obj_tag(v___x_1524_) == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
lean_dec_ref_known(v___x_1524_, 1);
v___x_1525_ = l_kidsOf(v___y_1518_, v___y_1519_);
v___x_1526_ = ((lean_object*)(l_main___closed__0));
v___x_1527_ = l_List_lengthTR___redArg(v___x_1525_);
v___x_1528_ = l_Nat_reprFast(v___x_1527_);
v___x_1529_ = lean_string_append(v___x_1526_, v___x_1528_);
lean_dec_ref(v___x_1528_);
lean_inc_ref(v___x_1512_);
v___x_1530_ = l_IO_FS_Stream_putStrLn(v___x_1512_, v___x_1529_);
if (lean_obj_tag(v___x_1530_) == 0)
{
lean_object* v___x_1531_; 
lean_dec_ref_known(v___x_1530_, 1);
lean_inc_ref(v_flush_1523_);
v___x_1531_ = lean_apply_1(v_flush_1523_, lean_box(0));
if (lean_obj_tag(v___x_1531_) == 0)
{
lean_object* v___x_1532_; 
lean_dec_ref_known(v___x_1531_, 1);
v___x_1532_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v___y_1518_, v___x_1512_, v_flush_1523_, v___x_1525_, v___x_1515_);
lean_dec(v___x_1525_);
if (lean_obj_tag(v___x_1532_) == 0)
{
lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1540_; 
v_isSharedCheck_1540_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1540_ == 0)
{
lean_object* v_unused_1541_; 
v_unused_1541_ = lean_ctor_get(v___x_1532_, 0);
lean_dec(v_unused_1541_);
v___x_1534_ = v___x_1532_;
v_isShared_1535_ = v_isSharedCheck_1540_;
goto v_resetjp_1533_;
}
else
{
lean_dec(v___x_1532_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1540_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1536_; lean_object* v___x_1538_; 
v___x_1536_ = lean_box(0);
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 0, v___x_1536_);
v___x_1538_ = v___x_1534_;
goto v_reusejp_1537_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v___x_1536_);
v___x_1538_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1537_;
}
v_reusejp_1537_:
{
return v___x_1538_;
}
}
}
else
{
lean_object* v_a_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1549_; 
v_a_1542_ = lean_ctor_get(v___x_1532_, 0);
v_isSharedCheck_1549_ = !lean_is_exclusive(v___x_1532_);
if (v_isSharedCheck_1549_ == 0)
{
v___x_1544_ = v___x_1532_;
v_isShared_1545_ = v_isSharedCheck_1549_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_a_1542_);
lean_dec(v___x_1532_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1549_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1547_; 
if (v_isShared_1545_ == 0)
{
v___x_1547_ = v___x_1544_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v_a_1542_);
v___x_1547_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
return v___x_1547_;
}
}
}
}
else
{
lean_dec(v___x_1525_);
lean_dec_ref(v_flush_1523_);
lean_dec(v___y_1518_);
lean_dec_ref(v___x_1512_);
return v___x_1531_;
}
}
else
{
lean_dec(v___x_1525_);
lean_dec_ref(v_flush_1523_);
lean_dec(v___y_1518_);
lean_dec_ref(v___x_1512_);
return v___x_1530_;
}
}
else
{
lean_dec_ref(v_flush_1523_);
lean_dec(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___x_1512_);
return v___x_1524_;
}
}
else
{
lean_dec(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___x_1512_);
return v___x_1522_;
}
}
v___jp_1550_:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; uint8_t v___x_1558_; 
v___x_1555_ = lean_string_append(v___y_1552_, v___y_1554_);
v___x_1556_ = ((lean_object*)(l_main___closed__1));
v___x_1557_ = lean_string_append(v___x_1555_, v___x_1556_);
lean_inc(v___y_1553_);
v___x_1558_ = l_cutFull(v___y_1553_);
if (v___x_1558_ == 0)
{
lean_object* v___x_1559_; 
v___x_1559_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___y_1517_ = v___x_1557_;
v___y_1518_ = v___y_1551_;
v___y_1519_ = v___y_1553_;
v___y_1520_ = v___x_1559_;
goto v___jp_1516_;
}
else
{
lean_object* v___x_1560_; 
v___x_1560_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2));
v___y_1517_ = v___x_1557_;
v___y_1518_ = v___y_1551_;
v___y_1519_ = v___y_1553_;
v___y_1520_ = v___x_1560_;
goto v___jp_1516_;
}
}
v___jp_1561_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; uint8_t v___x_1569_; 
lean_inc_ref(v___y_1563_);
v___x_1566_ = lean_string_append(v___y_1563_, v___y_1565_);
v___x_1567_ = ((lean_object*)(l_main___closed__2));
v___x_1568_ = lean_string_append(v___x_1566_, v___x_1567_);
lean_inc(v___y_1564_);
v___x_1569_ = l_isGoal(v___y_1564_);
if (v___x_1569_ == 0)
{
lean_object* v___x_1570_; 
v___x_1570_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___y_1551_ = v___y_1562_;
v___y_1552_ = v___x_1568_;
v___y_1553_ = v___y_1564_;
v___y_1554_ = v___x_1570_;
goto v___jp_1550_;
}
else
{
lean_object* v___x_1571_; 
v___x_1571_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2));
v___y_1551_ = v___y_1562_;
v___y_1552_ = v___x_1568_;
v___y_1553_ = v___y_1564_;
v___y_1554_ = v___x_1571_;
goto v___jp_1550_;
}
}
v___jp_1572_:
{
lean_object* v___x_1574_; 
v___x_1574_ = l_readNats(v___x_1511_);
if (lean_obj_tag(v___x_1574_) == 0)
{
lean_object* v_a_1575_; lean_object* v___x_1576_; uint8_t v___x_1577_; lean_object* v___x_1578_; 
v_a_1575_ = lean_ctor_get(v___x_1574_, 0);
lean_inc_n(v_a_1575_, 2);
lean_dec_ref_known(v___x_1574_, 1);
v___x_1576_ = l_subl(v_a_1575_);
v___x_1577_ = l_List_all___at___00main_spec__1(v___y_1573_, v_a_1575_, v___x_1576_);
v___x_1578_ = ((lean_object*)(l_main___closed__3));
if (v___x_1577_ == 0)
{
lean_object* v___x_1579_; 
v___x_1579_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___y_1562_ = v___y_1573_;
v___y_1563_ = v___x_1578_;
v___y_1564_ = v_a_1575_;
v___y_1565_ = v___x_1579_;
goto v___jp_1561_;
}
else
{
lean_object* v___x_1580_; 
v___x_1580_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2));
v___y_1562_ = v___y_1573_;
v___y_1563_ = v___x_1578_;
v___y_1564_ = v_a_1575_;
v___y_1565_ = v___x_1580_;
goto v___jp_1561_;
}
}
else
{
lean_object* v_a_1581_; lean_object* v___x_1583_; uint8_t v_isShared_1584_; uint8_t v_isSharedCheck_1588_; 
lean_dec(v___y_1573_);
lean_dec_ref(v___x_1512_);
v_a_1581_ = lean_ctor_get(v___x_1574_, 0);
v_isSharedCheck_1588_ = !lean_is_exclusive(v___x_1574_);
if (v_isSharedCheck_1588_ == 0)
{
v___x_1583_ = v___x_1574_;
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
else
{
lean_inc(v_a_1581_);
lean_dec(v___x_1574_);
v___x_1583_ = lean_box(0);
v_isShared_1584_ = v_isSharedCheck_1588_;
goto v_resetjp_1582_;
}
v_resetjp_1582_:
{
lean_object* v___x_1586_; 
if (v_isShared_1584_ == 0)
{
v___x_1586_ = v___x_1583_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1587_; 
v_reuseFailAlloc_1587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1587_, 0, v_a_1581_);
v___x_1586_ = v_reuseFailAlloc_1587_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
return v___x_1586_;
}
}
}
}
}
else
{
lean_object* v_a_1590_; lean_object* v___x_1592_; uint8_t v_isShared_1593_; uint8_t v_isSharedCheck_1597_; 
lean_dec_ref(v___x_1512_);
lean_dec_ref(v___x_1511_);
v_a_1590_ = lean_ctor_get(v___x_1513_, 0);
v_isSharedCheck_1597_ = !lean_is_exclusive(v___x_1513_);
if (v_isSharedCheck_1597_ == 0)
{
v___x_1592_ = v___x_1513_;
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
else
{
lean_inc(v_a_1590_);
lean_dec(v___x_1513_);
v___x_1592_ = lean_box(0);
v_isShared_1593_ = v_isSharedCheck_1597_;
goto v_resetjp_1591_;
}
v_resetjp_1591_:
{
lean_object* v___x_1595_; 
if (v_isShared_1593_ == 0)
{
v___x_1595_ = v___x_1592_;
goto v_reusejp_1594_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_a_1590_);
v___x_1595_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1594_;
}
v_reusejp_1594_:
{
return v___x_1595_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_a_1598_){
_start:
{
lean_object* v_res_1599_; 
v_res_1599_ = _lean_main();
return v_res_1599_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v___y_1600_, lean_object* v_val_1601_, lean_object* v___x_1602_, lean_object* v_as_1603_, lean_object* v_as_x27_1604_, lean_object* v_b_1605_, lean_object* v_a_1606_){
_start:
{
lean_object* v___x_1608_; 
v___x_1608_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v___y_1600_, v_val_1601_, v___x_1602_, v_as_x27_1604_, v_b_1605_);
return v___x_1608_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v___y_1609_, lean_object* v_val_1610_, lean_object* v___x_1611_, lean_object* v_as_1612_, lean_object* v_as_x27_1613_, lean_object* v_b_1614_, lean_object* v_a_1615_, lean_object* v___y_1616_){
_start:
{
lean_object* v_res_1617_; 
v_res_1617_ = l_List_forIn_x27_loop___at___00main_spec__2(v___y_1609_, v_val_1610_, v___x_1611_, v_as_1612_, v_as_x27_1613_, v_b_1614_, v_a_1615_);
lean_dec(v_as_x27_1613_);
lean_dec(v_as_1612_);
return v_res_1617_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_KO(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_nP = _init_l_nP();
lean_mark_persistent(l_nP);
l_fullM = _init_l_fullM();
lean_mark_persistent(l_fullM);
l_hiM = _init_l_hiM();
lean_mark_persistent(l_hiM);
l_allM = _init_l_allM();
lean_mark_persistent(l_allM);
return lean_io_result_mk_ok(lean_box(0));
}
char ** lean_setup_args(int argc, char ** argv);
#if defined(WIN32) || defined(_WIN32)
#include <windows.h>
#endif
lean_object* run_main(int argc, char ** argv) {
    return _lean_main();
}
int main(int argc, char ** argv) {
#if defined(WIN32) || defined(_WIN32)
  SetErrorMode(SEM_FAILCRITICALERRORS);
  SetConsoleOutputCP(CP_UTF8);
#endif
  lean_object* res;
  argv = lean_setup_args(argc, argv);
  res = initialize_KO(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = 0;
    lean_dec_ref(res);
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
