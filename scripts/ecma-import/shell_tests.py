#!/usr/bin/env python3
"""Run pinned Test262 scripts on a script shell.

A fresh process per file and mode isolates globals. The hash covers the
ordered file names, harness and test bodies before any file is executed.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from source import TARGET
import resource_tests

REVISION = "3bdf15a6e251c469fea90cc613486b84272785a7"
VIEW_GETTERS = tuple("test/built-ins/DataView/prototype/" + k for k in ("buffer", "byteLength", "byteOffset"))
VIEW_METHODS = {
    "test/built-ins/DataView/prototype/getBigInt64": "a37d214206580349b35990fa05c78958f2d70c2b416ce91f5e82fb5f2e4ee65f",
    "test/built-ins/DataView/prototype/getBigUint64": "8a0f539c75522a62d2d9c6529b4388c4c4431041c4bb8296b559035ee7cd61c0",
    "test/built-ins/DataView/prototype/getFloat16": "c8e66dfbdd4ace2a1a5f10cc027ee7866644d230685690e056d33026df65048e",
    "test/built-ins/DataView/prototype/getFloat32": "a5a0670c372499d6805edcd1a5bee524bd2a6d227546efd095c1324d92da486e",
    "test/built-ins/DataView/prototype/getFloat64": "7e61d1bab81f3b7f5ec9736441a7d6bd9679e85b036576fa18d0e1ce90764dcd",
    "test/built-ins/DataView/prototype/getInt16": "a4e51c652b509edb649347c49fee07ca8b3170b16f6dfb17f4a4cdcf29b2dcc8",
    "test/built-ins/DataView/prototype/getInt32": "fa337ff62ac091202fa920080f3162e8fae28d975095a7272edc99df2c13bc5f",
    "test/built-ins/DataView/prototype/getInt8": "9dd676cd33124f3894b571ab28fc20c6bda00572889bcb5f142a34f8f4d6e677",
    "test/built-ins/DataView/prototype/getUint16": "c1c57cad6b4f197dcf94e8a94808351f199e065e67f2671ab0a00a0c6fd4f56e",
    "test/built-ins/DataView/prototype/getUint32": "519a6c2bdf4968ffddd2d0cb1f2276aa111c1aebd58141861c23f1b6c1927a65",
    "test/built-ins/DataView/prototype/getUint8": "5cf08cca712c937512cd947a208a488f51b9c4aa5e6d51e6de27d588af378c6c",
    "test/built-ins/DataView/prototype/setBigInt64": "d6895f7b0ad422e830d5bfe057b5156e39609790806e09e772dad0dba8827233",
    "test/built-ins/DataView/prototype/setBigUint64": "5cdc5494be82eb70dab96834b6287cb1fc28934e555334d025d46ffb5277f436",
    "test/built-ins/DataView/prototype/setFloat16": "d334d47caf8a7516bf7aebc8e7efe8dfbf59c2e74dce7797394713324ff43c57",
    "test/built-ins/DataView/prototype/setFloat32": "51ff5c016986d3dbedb83713f72f62aff68449ab34345d810a86de556437a7c0",
    "test/built-ins/DataView/prototype/setFloat64": "23a03eae289b19b2c8453892ded37e89f3c778d4e10987a266030a8ac0b8d305",
    "test/built-ins/DataView/prototype/setInt16": "49b8d6ae5878e4782204fcfbab64cf001740ee8381dadfc340c734fd37f902f3",
    "test/built-ins/DataView/prototype/setInt32": "c979e1f1d60e6748fbd747f010ca010d0feca11c1b0581436ddca3b5147cb6c4",
    "test/built-ins/DataView/prototype/setInt8": "f2f07a022c2e24a167eeccb70b14299fa309f395fcecf740d3f7363824ba0e70",
    "test/built-ins/DataView/prototype/setUint16": "983a413d224330deb120b35ce876b028fa324a28391ac1595d3d370dcfc723a2",
    "test/built-ins/DataView/prototype/setUint32": "380beb48870f2290171eecdbc906039381b886b784f355a6f558776c7c01fa8c",
    "test/built-ins/DataView/prototype/setUint8": "f01cc27b01e6fbb88b5715ff0b6d64e57ed54f0323211b82c3e0ea386fcf3fc7",
}
TYPED_GETTERS = {
    "test/built-ins/TypedArray/prototype/length": "169f507ab84de7b5c8259e44c15510fe310c5d842e088a6785297013783d57ad",
    "test/built-ins/TypedArray/prototype/byteLength": "5f29d9a1e364ee0638e1905c16dd407586f99e2b3efacadfb1e52aea08ce6cb0",
    "test/built-ins/TypedArray/prototype/byteOffset": "813cfe6c34a2c8be4dcb56d18d1ef83f733946018a11077e4e51fe7278ce6adc",
    "test/built-ins/TypedArray/prototype/buffer": "e3d08e8644250ab78961eae1454206406737cf8662feb027d51878ac046b7267",
    "test/built-ins/ArrayBuffer/isView": "9bc39061ff19bb73d1c921a419bc2595e1597c7c6f16e48b3463992bc7001435",
    "test/built-ins/ArrayBuffer/prototype/byteLength": "b0a27b1758ae8fcce4eb891efb582d09e35bb3787d187623a54fbd52eaa0752b",
    "test/built-ins/SharedArrayBuffer/prototype/byteLength": "f3e14d84ecd089053ca7b0e7b1095104f87bfe5e4868eef6eafca8d2f6367e04",
    "test/built-ins/TypedArray/prototype/length/BigInt": "073d702a1f8a846e122bdc8f0d42282b4384f2baa449e755627d8b36187ae38d",
    "test/built-ins/TypedArray/prototype/byteLength/BigInt": "3d23149b33f3865686b55e813d735ec21ac3399f1af82f001ea05037da81d383",
    "test/built-ins/TypedArray/prototype/byteOffset/BigInt": "5e189e0fe69d04251b0c090012c76993269bd2f6c1cac3733f90f92e4410ec65",
    "test/built-ins/TypedArray/prototype/buffer/BigInt": "06cabceae92ab20150e542998f4f410a159821f0020aead8df7a0e428f60a780",
}
TYPED_CONSTRUCTORS = {
    "test/built-ins/TypedArrayConstructors/ctors/buffer-arg": "08ef33b77385f86a61db6430d6424a221837de184f9436818a6fece959c79860",
    "test/built-ins/TypedArrayConstructors/ctors-bigint/buffer-arg": "c7389198adc2c134bb1abf813fb2f7130ac8040a176a6ae12126078173cf3f3e",
}
TYPED_INDEX = {
    "test/built-ins/TypedArrayConstructors/internals/Get": "a7eab723c091d63699812e0c37e8ef0fabf9680a7ebcb15f27fd332f34f69f92",
    "test/built-ins/TypedArrayConstructors/internals/Get/BigInt": "97a345e475c3a27f0b9c1ce2909cc292b8c8f810cc2cbe0d0136cec5494bb026",
    "test/built-ins/TypedArrayConstructors/internals/Set": "00933ba1973f3ce1610dba4861db9eef20008ebdadb61f6b43ce1a6f3251bc28",
    "test/built-ins/TypedArrayConstructors/internals/Set/BigInt": "7d258a9e1a7b0af25fd0b411a8bed1d1fa090f9c0e9823bb8ed5025ce15c16e5",
    "test/built-ins/TypedArrayConstructors/internals/HasProperty": "150ed14ab5504f55bb9f9a8ad0de4a1eb5b35b0f32661013fe103b5d92e0146b",
    "test/built-ins/TypedArrayConstructors/internals/HasProperty/BigInt": "318c125bd10b713522c41d0caf8a8df6ffccac25cd8df6ae49197cf89803c5bd",
}
TYPED_OWN = {
    "test/built-ins/TypedArrayConstructors/internals/GetOwnProperty": "b5d038d7faf7990c0e80a815bd84dc8a75729ed241e6bf202505b1e8640cba71",
    "test/built-ins/TypedArrayConstructors/internals/GetOwnProperty/BigInt": "d6fbbdbbff514a30fa056ff632f8c69b7112bb3dde4c3f104a1eba8cde9a7428",
    "test/built-ins/TypedArrayConstructors/internals/Delete": "8660c5ce43b9d9893d5b5298db258d53aca66cb35a65eeb2076ecd0ed891d6e0",
    "test/built-ins/TypedArrayConstructors/internals/Delete/BigInt": "9575c0674593e7ee1e0bd2bde787f1fe90aefdce843edb206a16dda6b4766188",
}
TYPED_DEFINE = {
    "test/built-ins/TypedArrayConstructors/internals/DefineOwnProperty": "b182a5c9ec88e6eee6b55a0eab328208a96406fcc6a5b9aceeb0f29405a982c3",
    "test/built-ins/TypedArrayConstructors/internals/DefineOwnProperty/BigInt": "997e8aa745453334c9205587417970918c7453c474f8e96e09bf73527a5aab7c",
}
VIEWS = (*VIEW_GETTERS, *VIEW_METHODS, *TYPED_GETTERS, *TYPED_CONSTRUCTORS, *TYPED_INDEX, *TYPED_OWN, *TYPED_DEFINE)
STRING_IS_WELL_FORMED = "test/built-ins/String/prototype/isWellFormed"
STRING_TO_WELL_FORMED = "test/built-ins/String/prototype/toWellFormed"
NUMBER_FINITE = "test/built-ins/Number/isFinite"
NUMBER_INTEGER = "test/built-ins/Number/isInteger"
NUMBER_NAN = "test/built-ins/Number/isNaN"
NUMBER_SAFE = "test/built-ins/Number/isSafeInteger"
BOOLEAN_VALUE_OF = "test/built-ins/Boolean/prototype/valueOf"
NUMBER_VALUE_OF = "test/built-ins/Number/prototype/valueOf"
BIGINT_VALUE_OF = "test/built-ins/BigInt/prototype/valueOf"
STRING_VALUE_OF = "test/built-ins/String/prototype/valueOf"
SYMBOL_VALUE_OF = "test/built-ins/Symbol/prototype/valueOf"
BOOLEAN_TO_STRING = "test/built-ins/Boolean/prototype/toString"
STRING_TO_STRING = "test/built-ins/String/prototype/toString"
SYMBOL_PRIMITIVE = "test/built-ins/Symbol/prototype/Symbol.toPrimitive"
NUMBER_CALL = "test/built-ins/Number"
BOOLEAN_CALL = "test/built-ins/Boolean"
BIGINT_CALL = "test/built-ins/BigInt"
BIGINT_TEXT = BIGINT_CALL + "/prototype/toString"
AS_INT_N = "test/built-ins/BigInt/asIntN"
AS_UINT_N = "test/built-ins/BigInt/asUintN"
STRING_AT = "test/built-ins/String/prototype/at"
STRING_CHAR_AT = "test/built-ins/String/prototype/charAt"
STRING_CHAR_CODE_AT = "test/built-ins/String/prototype/charCodeAt"
STRING_CODE_POINT_AT = "test/built-ins/String/prototype/codePointAt"
STRING_FROM_CODE_POINT = "test/built-ins/String/fromCodePoint"
STRING_ITERATOR = "test/built-ins/String/prototype/Symbol.iterator"
STRING_NEXT = "test/built-ins/StringIteratorPrototype/next"
MAP_GET_OR_INSERT = "test/built-ins/Map/prototype/getOrInsert"
MAP_GET_OR_INSERT_COMPUTED = "test/built-ins/Map/prototype/getOrInsertComputed"
MAP_HAS = "test/built-ins/Map/prototype/has"
MAP_DELETE = "test/built-ins/Map/prototype/delete"
MAP_GET = "test/built-ins/Map/prototype/get"
MAP_SET = "test/built-ins/Map/prototype/set"
MAP_FOREACH = "test/built-ins/Map/prototype/forEach"
MAP_SIZE = "test/built-ins/Map/prototype/size"
MAP_CLEAR = "test/built-ins/Map/prototype/clear"
SET_ADD = "test/built-ins/Set/prototype/add"
SET_DELETE = "test/built-ins/Set/prototype/delete"
SET_HAS = "test/built-ins/Set/prototype/has"
SET_CLEAR = "test/built-ins/Set/prototype/clear"
SET_FOREACH = "test/built-ins/Set/prototype/forEach"
SET_SIZE = "test/built-ins/Set/prototype/size"
LOGICAL = "test/language/expressions/logical-assignment"
SIMPLE = "test/language/expressions/assignment"
ANNEX = "test/annexB/language/expressions/logical-assignment"
EQ = "test/language/expressions/equals"
NE = "test/language/expressions/does-not-equals"
STRICT_EQ = "test/language/expressions/strict-equals"
STRICT_NE = "test/language/expressions/strict-does-not-equals"
WEB_EQ = "test/annexB/language/expressions/equals"
WEB_NE = "test/annexB/language/expressions/does-not-equals"
WEB_STRICT_EQ = "test/annexB/language/expressions/strict-equals"
WEB_STRICT_NE = "test/annexB/language/expressions/strict-does-not-equals"
LT = "test/language/expressions/less-than"
GT = "test/language/expressions/greater-than"
LE = "test/language/expressions/less-than-or-equal"
GE = "test/language/expressions/greater-than-or-equal"
REL = "test/language/expressions/relational"
TYPEOF = "test/language/expressions/typeof"
WEB_TYPEOF = "test/annexB/language/expressions/typeof"
DATE = "test/built-ins/Date/prototype/Symbol.toPrimitive"
ACCESS = "test/language/expressions/property-accessors"
DELETE = "test/language/expressions/delete"
WITH = "test/language/statements/with"
SUPER = "test/language/expressions/super"
IN = "test/language/expressions/in"
NONEXTENSIBLE = "test/language/statements/class"
ELEMENTS = NONEXTENSIBLE + "/elements"
OBJECT_EXT = "test/built-ins/Object/isExtensible"
ENUMERATION = {
    "test/built-ins/Object/keys": "4a4fb63dbb54a49c39420c693abf84f4b8470992893a5e7abd764d50d006601f",
    "test/built-ins/Object/values": "ee106479568784df4eda4a6a5a15926c7a0f0d532b70656ef5b2588d24d929fc",
    "test/built-ins/Object/entries": "2eb8e77ddb736d3736becc81d15c7a50eb7121a519068644fd7901c24577b572",
}
PROXY_KEYS = {
    "test/built-ins/Proxy/ownKeys": "93d30dfcca22f9442dc483af5ce905cc670872cd6fac53c6b0f4e9fc35e20494",
}
OWN_KEYS = {
    "test/built-ins/Reflect/ownKeys": "30686adc0a35c519044496e954e6ca260dd57c0f3b19fca6be1085adbc3e177f",
    "test/built-ins/Object/getOwnPropertyNames": "0eff2c9352b6a397f3d0a410479adf6cefda9728b83aa0c2bf28010c39b0d11c",
    "test/built-ins/Object/getOwnPropertySymbols": "a878ceffe2f335beb03b1a080c4c652c39f302503fb09dcd5e0ebbb46dfd0ac0",
}
OWN_DESCRIPTORS = {
    "test/built-ins/Object/getOwnPropertyDescriptors": "7c4812cf330317ecac3fbedfc045f93b3984418fa256f7fabedc5e3471d1e9a8",
}
BATCH = {
    "test/built-ins/Object/defineProperties": "a5e57a3a87c8900f2fd637c6de626905337bb80b11aa56e61d7d19ba25e4728a",
    "test/built-ins/Object/create": "37d1fcf2a70748e8714d51a012d09a6314b7b8b2565210ae2d509ed202ac0d91",
}
PUBLIC_LOOKUP = {
    "test/built-ins/Reflect/getOwnPropertyDescriptor": "83d6588d9d8ee23c87b27e4241a214d21fe057711510e3857de38679fad4a624",
    "test/built-ins/Object/getOwnPropertyDescriptor": "f3581573af39bdf4c3ae6a7c6a138b142610efd0ed61967c129f39aae8b4628f",
}
PUBLIC_DEFINE = {
    "test/built-ins/Reflect/defineProperty": "c20df00dda03d9e4020dd1a2c9e053c12ab6dd0223a4683293d7afff0d26a09b",
    "test/built-ins/Object/defineProperty": "9301246c79d451b9114d2bca1aa790f2b5235d29166b5de55a296bbffb11a248",
}
REFLECT_METHODS = {
    "test/built-ins/Reflect/deleteProperty": "7658fb3a1020c404688ebf6f1e85348a5d841e2a01751225a7eb5b49a59af5b9",
    "test/built-ins/Reflect/get": "4f550c2d21c020f2fca24fa65c579ef1a87f1aefd0be61da9c6c48904348ddf2",
    "test/built-ins/Reflect/has": "59d6e6df7e610a7de2afe7ee1aa5789ebdfd07c96b34c21d922dba252ac0d2cb",
    "test/built-ins/Reflect/set": "042711190852369cac4b61cbc1372b2bc2341d6d73e5d559bba19aa3ffb7309f",
}
REFLECT_EXT = "test/built-ins/Reflect/isExtensible"
PROXY_EXT = "test/built-ins/Proxy/isExtensible"
# BigInt cases in each binary or unary operator folder, including
# observable conversions and the boundary with Number operands.
F16ROUND = "test/built-ins/Math/f16round"
FROUND = "test/built-ins/Math/fround"
MATH_CASTS = {
    F16ROUND: "988c8bf8d1f0ac004d7477d03cb96b575f442d15ff532420faa831c2eb4a1a3e",
    FROUND: "5923111a4eeb9afa7747e43662ec00bdf73b79a190b3461f8d8ea8ead5aa237f",
}
MATH_ROUNDING = {
    "test/built-ins/Math/ceil": "f25b423b2e5b8c5dadd9994b407b540d115f248c2f0238112e3b14c434e7aaa8",
    "test/built-ins/Math/floor": "b879d415ea1af1da71a6818aec4fa7dfe2581cd9e3af6edd0c0c14587fd8c3ab",
    "test/built-ins/Math/round": "4894cb32c2580f48289ed852323210b137bb66d5ea7cc85cc25069e4f1f56621",
    "test/built-ins/Math/trunc": "ffb8be2d1b5a17c6de67a31fec062e1b1c7d0fbb04bc820828fad161bd44a277",
}
BIGINT_OPERATORS = {
    "test/language/expressions/" + op: digest for op, digest in (
        ("addition", "4c47ab6e51f096b4084974f057cec0b41a07022c98d827787e1023214eed4490"),
        ("subtraction", "675b80609545185ad90df243276b30e5986d624cb6ffdb3415695c225bbecb82"),
        ("division", "8ba9eabfa70978f8fb3746b0150fd7e5c315dcaa49877acbc50d798f19dc0542"),
        ("modulus", "39a691dc926d1f93b8c4d4ae6f9e4a151adaf93ea79e61a6be095f5fcd18c3df"),
        ("exponentiation", "3acfe9240ed870f426988b6572f9757e31d409cdd89568207223e776e14c78e9"),
        ("multiplication", "d084a0fba8233d9618fd473e22913dc1c1c108b0d0b818de1b283b30848a613b"),
        ("left-shift", "0f74a6dac08b5115f3bda8d8ee9021700cebda6827699276a04a0440a17582be"),
        ("right-shift", "d9e4cd98c227e395bcb2a2bcf0e35d0286da64a8eeb4c5ca4916b762969070b6"),
        ("unsigned-right-shift", "f6243127c78e958e7f0343606a3eaeffcfb90bce108851251859380dfdafac32"),
        ("bitwise-and", "d973387762c374f2db0433dcad34076fe79992cd2679811d9c53634b8cf3a762"),
        ("bitwise-or", "03213a0dacaffcecb7fbe3ea62f2fb3712dc5547456f671e653c5054e5c511d7"),
        ("bitwise-xor", "b19bd38b00b650481c66e5198637d81a297168e42edeabd6eba30a3ef561d4dc"),
        ("bitwise-not", "1f96c596ea7445546625b81696bd14b1fa15bff991ce2f7a6a3cbba095bb5ea4"),
        ("unary-minus", "966395b4b4a02425910736c8aa2f1d5285601d2d481408cca3c905c68b711dcc"),
    )
}
GENERATOR_GROUPS = {
    "test/built-ins/GeneratorPrototype": "9b10f8afb606f27bce3aaea351d9ada34ad38c96a61a899d5a6e0190e9dc9923",
    "test/built-ins/GeneratorPrototype/next": "090c5764cd6a1067d9ffa0d2ec707b778ee24bed5a683385d9345e2ff64a534e",
    "test/built-ins/GeneratorPrototype/return": "0711cd7df622fc686ce1bbed313b258cdfb0feeaa776ef015ef75296f19322d5",
    "test/built-ins/GeneratorPrototype/throw": "180635ac3a23b40af099c24ebde148ed04503378088014e1721e088c1b537803",
}
# The parameter syntax and declaration groups already pin other selections
# under these directories. Give this runtime selection its own root and hash.
GENERATOR_ENTRY = "test"
# Select the iterator scripts independently of the loop binding group.
ITERATOR_LOOPS = "test/language"
ARGUMENTS = "test/language/arguments-object"
ARGUMENT_GROUPS = {
    ARGUMENTS: "8676dab411c37f3f96c42b04079d1236a13df4f2c80dfe5ff58c2edd2b36df84",
    ARGUMENTS + "/mapped": "2b413cf25204c9cfa4973bca7ab99f7e6f55b937f13308ff16d52aa18c25eaef",
    ARGUMENTS + "/unmapped": "c203d9a531c9270302139020fcfe95f2298073de492c0ea207fcf8903a7e1d51",
}
OWNERSHIP = {
    "test/built-ins/Proxy/getOwnPropertyDescriptor": "9e193e508b9f8c55db453d5972866b779654b7ae2ff014ac6dfe81c551d6ae8a",
    "test/built-ins/Object/hasOwn": "41fdab7a88aafaf15d3d9ec0b7bb52613d181344c6b4a06dfb5039172f86ca4b",
    "test/built-ins/Object/prototype/hasOwnProperty": "20b44cc667398709927b7e618f6f43bd28766d0d8ad6a3a9cfa15b87e8285c98",
    "test/built-ins/Object/prototype/propertyIsEnumerable": "6163a13943769c46d5f0d991d70901f7484ec2995ca4ecf4e4f11ee9da4d64be",
}
BLOCK = {
    "test/language/statements/switch": "d4eb9db7233c88a418133c24ccf304484b214ed26c7941ae3cd1daa5c5555354",
    "test/language/statements": "57e140cfd7dd5561cc435b0590b9287a2b6ef7c3cc5fb21c4091f82287f63f5a",
    "test/built-ins/Function": "d0d9afbd851350f37097998e55e17bd3784502152c1ce22d09c46331e06f0a4e",
    "test/built-ins/GeneratorFunction": "75450114b6ea39ae9ca9bfbd6dc69d7d9c3ebd135f5d7bb8c8add36ff18e85cb",
    "test/built-ins/AsyncFunction": "906ec28c253bee31e44687385078f4817e0c92e7257a007ebb5a5227f8e7883b",
    "test/built-ins/AsyncGeneratorFunction": "4b31769422733d0d26724797abf4d1a3db4c17bdbd8a0c5586969d405c21b8a5",
}
LOCALS = {
    "test/language/eval-code/direct": "dce44c1e68e99122289761d6036eea4ec7d11a65c4445c4950324840375138c4",
    "test/language/expressions": "8ca2132e70c8f77e5f2a4bc2c99d13dc339e367c8f49654e5ea62291470d5279",
}
SCOPE = {
    "test/language/statements/block": "7007bad5a5c146773c51752ae63dfd4a485f3bf5d21be2215a9423be04cc8dec",
    "test/language/statements/switch/syntax/redeclaration": "41fbeedf2bab998f8290a33a4aa33b3bcaf3b418fd38eab4e6767258e0898621",
    "test/language/statements/try": "0e53d62554332cfbb1debeba4af030b636def534989e2b4ce86043539d18ce4b",
    "test/annexB/language/statements/try": "a8f6d4af6bd3a18203b97a6a91e54612cc2d5be00bf4e33c0f0c59f7380ea377",
    "test/language/statements/for": "879213713e577572e8a67e24a44b18cd6a6f65612e52c84b8955a76951ff084d",
    "test/language/statements/for-in": "a38f05fbebbb51bc3b0eb9112866191a4bae16dd96f51bd3d1e5bed751bc7060",
    "test/language/statements/for-of": "f42e7f144383d71a8cc3cfa1c21534486c99b783b3a8e288f41c911edb914024",
    "test/annexB/language/function-code": "9e609ccca49009355ab84408939718835ec122ee9549b1cc08ef9600ba998328",
    "test/annexB/language/global-code": "a85b42217fb6bc91aed66b0a989c7aa491c46aa067e2ef3a284c7f1d79855d13",
    "test/language/module-code": "fd0642c3a22888d89c4b8b1996de98827aff6d4793aac974612e8f09d038edb2",
}
LEXICAL = {
    "test/language/statements/const": "a37b88ea6d908286db4f696658325dcd8e8aecece7ac188c184d20eb9f344518",
    "test/language/statements/const/syntax": "97c6ee192c148318cdbc0b1b5e60e59f8bf9fc7463c8b4eda04d73e2e3ed5cbf",
    "test/language/statements/const/dstr": "8fda1d56e8c46a099445423ac69a27c6a7c34fbe674f18a9ec41d2195b84f1c7",
    "test/language/statements/let": "1df580b0b62f4fcf997492c9682c4809fd290ee369185e02ea4fa1320190bfbf",
    "test/language/statements/let/syntax": "d53024b1a73dab82d29643493dd7e783c2d2bb64a4162b70700b2e19aa17dd10",
    "test/language/statements/let/dstr": "db1a4779e36eb2a95b31043cfc3d876218663e796bc084303cb1f37d01079396",
}
IDENTIFIERS = {
    "test/language/identifiers": "8883666fe296f22c7ce86024334577e0f707589c7b40afb31876cd17c661751a",
    "test/language/reserved-words": "b5b01bb87282a9ca045bb96bde552bfc56254a222a7e74a6b806a10343ae1b56",
    "test/language/keywords": "de5921153387900b96eb6f62dff16348f6a5c50a96d356beadc3aed0675dd14d",
    "test/language/future-reserved-words": "97a1317dd5d5d080850abff4ce607d5316b63532708d5a1f8a6ae7dcf5123b41",
}

# Include generated async scripts and the duplicate-parameter parse
# negatives, in both forms of a function and all four method families.
PARAMETERS = {
    "test/language/statements/function": "e3543ef81ca7c7c18d62b375195d5c6087d3c7a341481757a01d467c493fca47",
    "test/language/statements/generators": "0d1a10160ca1d1603919661cee5d885acdbe1bc03a6ce7694bc90d544c9c212f",
    "test/language/statements/async-generator": "01ba1c7f857381f474e6b5106b7f2ea5653eeebb7c380ee916d8fe33e940d8b4",
    "test/language/statements/async-function": "293d73f775831bbe8b6e2e7cdff9ce6f10684fa0d03456cb7ef1c06857b2ff7a",
    "test/language/statements/class/method": "320ed80bc907d2f9236c272d8ab4059734351663881b7a96b9f91411da81975b",
    "test/language/statements/class/gen-method": "586bf0b3f42084918ca167c52a59c4d12736d3e76ba61f4f91fcaea010166719",
    "test/language/statements/class/async-method": "2c91978e27bd29ee81e39cf7c16560c0668a0196315224ca7075ae905d34cbd2",
    "test/language/statements/class/async-gen-method": "c351fe20fc4bdb71883fc870410956067a59e29f6aa24be7bd24389b4bf2e2e3",
    "test/language/expressions/function": "9812c208fd414bf13b1522f06b39520efb5dea2d5cfeefe78caa7b4403960605",
    "test/language/expressions/generators": "9a0c232efd6249f24a81ad0ee05e226a9176ff30ada9922ade92466a7a99cefa",
    "test/language/expressions/async-generator": "de25b655a08bfde70ec3fa41057b0cb869cbcbc9ff29bbff61b580640f45ff37",
    "test/language/expressions/async-function": "326dfcb96d172f6611e405acde1c6dde6806bca18f83e4b1a0dfaa91cc0f474d",
    "test/language/expressions/arrow-function": "fcd32e7134160d700810dd732e33e7e3429ffb0abee3954cdb5f8eefa81fe7e9",
    "test/language/expressions/arrow-function/syntax/early-errors": "e63b0bfaecf7f5e4c7e7672351643e277965aa25c6eb8ab5021550143f9ba137",
    "test/language/expressions/async-arrow-function": "b9d063c9cc5e220ed81cfe5942f499e5a0091dbf2fea27173abed888f84e2e59",
    "test/language/expressions/object/method-definition": "200da9a9d93e4047d277937102b5b14e7ea9700e5f92da684f81c41345e2aa97",
    "test/language/expressions/class/method": "685589d5ee94269511a3eba28abd329fa51e1ebc98a72124734148343c556897",
    "test/language/expressions/class/gen-method": "78bf5e39b2e16ed637b9e834f10b540eab9ac64bc1b6c89c49d7f21eb68e4e3a",
    "test/language/expressions/class/async-method": "b24b5082625095e7a80814771b1aaf554a99a3fa94ccf1538397a2971336bf3e",
    "test/language/expressions/class/async-gen-method": "ee87150e38d583c0c608c23c511649b907d6208c4ac7c9a2b7a58630f4f7ec22",
}
PARAMETER_CASES = (
    "*params*duplicat*.js", "*param-duplicated*.js", "*params-trailing-comma*.js", "*duplicate-parameters*.js",
    "*no-duplicates*.js", "*use-strict-with-non-simple-param*.js", "*destructuring-param-strict-body.js",
    "*rest-param-strict-body.js", "*length-dflt.js", "length-property-descriptor.js",
)

# SuperCall and most of the class grammar are outside this comparison.
# Keep related initializers, private operations, proxy and ordering tests.
LOOP_BINDINGS = ("head-const-bound-names-*.js", "head-let-bound-names-*.js", "head-var-bound-names-*.js")
GENERATOR_PROPERTIES = (
    "instance-length.js", "instance-name.js", "instance-prototype.js", "instance-construct-throws.js",
)
SELECT = {
    # At this pin one complete for-of test lacks the dot before js.
    "test/language/statements/using": ("*.js", "initializer-disposed-at-end-of-each-iteration-of-forofstatementjs"),
    GENERATOR_ENTRY: tuple("language/statements/generators/" + pattern for pattern in (
        "dflt-params-*.js", "default-proto.js", "prototype-*.js",
        "generator-created-after-decl-inst.js", "no-yield.js", "return.js",
    )),
    ITERATOR_LOOPS: ("statements/for-of/iterator-*.js", "statements/for-of/generator-*.js"),
    # The pinned scope-lex-let.js still has /*{ body }*/ in place of its declaration.
    "test/language/statements/switch": (
        "scope-lex-async-*.js", "scope-lex-class.js", "scope-lex-const.js", "scope-lex-generator.js",
        "scope-lex-open-*.js", "scope-lex-close-*.js", "scope-var-*.js",
    ),
    "test/language/statements": (
        "generators/prototype-*.js", "generators/invoke-as-constructor.js", "generators/name.js",
        "function/name-unicode.js",
    ),
    "test/built-ins/Function": ("property-order.js", "instance-name.js"),
    "test/built-ins/GeneratorFunction": GENERATOR_PROPERTIES,
    "test/built-ins/AsyncFunction": ("instance-*.js",),
    "test/built-ins/AsyncGeneratorFunction": GENERATOR_PROPERTIES,
    "test/language/eval-code/direct": (
        "lex-env-*.js", "var-env-*-init-local-*.js", "var-env-lower-lex-*.js",
        "var-env-*-non-strict.js", "var-env-*-strict-*.js", "block-decl-*.js",
    ),
    "test/language/expressions": ("function/named-*-reassign-fn-name-*.js", "function/scope-name-*.js"),
    "test/language/statements/block": ("scope-*.js",),
    "test/language/statements/try": ("early-catch-*.js", "catch-parameter-boundnames-*.js"),
    **{"test/language/statements/" + loop: LOOP_BINDINGS for loop in ("for", "for-in", "for-of")},
    "test/annexB/language/function-code": ("block-decl-*.js", "switch-*.js", "function-redeclaration-*.js"),
    "test/annexB/language/global-code": ("block-decl-*.js", "switch-*.js"),
    "test/language/module-code": ("early-dup-top-function*.js", "early-dup-lex.js", "early-lex-and-var.js"),
    **dict.fromkeys(PARAMETERS, PARAMETER_CASES),
    **{folder: ("*bigint*.js",) for folder in BIGINT_OPERATORS},
    SUPER: ("prop-*.js",),
    NONEXTENSIBLE: (
        "elements/private-class-field-on-nonextensible-objects.js",
        "subclass/private-class-field-on-nonextensible-return-override.js",
    ),
    ELEMENTS: (
        "privatefield*.js", "privategetter-*.js", "privatemethods-*.js", "private-method-double-initialisation*.js",
        "class-field-*.js", "get-access-of-missing-private-getter.js",
        "set-access-of-missing-private-setter.js", "set-access-of-private-method.js", "public-class-field-*.js",
        "fielddefinition-initializer-abrupt-completion.js", "super-fielddefinition-initializer-abrupt-completion.js",
        "ctor-called-after-fields-init.js", "abrupt-completition-on-field-initializer.js",
    ),
}
DONE = "doneprintHandle.js"
TYPED_HELPERS = ("detachArrayBuffer.js", "propertyHelper.js", "testTypedArray.js")
HELPERS = {
    **{p: hs for p, (_, hs) in resource_tests.RESOURCES.items()},
    GENERATOR_ENTRY: ("propertyHelper.js",),
    **{p: ("isConstructor.js", "propertyHelper.js") for p in GENERATOR_GROUPS},
    "test/built-ins/GeneratorPrototype": ("propertyHelper.js",),
    ARGUMENTS: ("propertyHelper.js", DONE),
    ARGUMENTS + "/mapped": ("propertyHelper.js",),
    ARGUMENTS + "/unmapped": ("propertyHelper.js",),
    "test/built-ins/Proxy/getOwnPropertyDescriptor": ("propertyHelper.js",),
    **dict.fromkeys((p for p in OWNERSHIP if "/Object/" in p), ("propertyHelper.js", "isConstructor.js")),
    **dict.fromkeys(BLOCK.keys() - {"test/language/statements/switch"}, ("propertyHelper.js",)),
    "test/annexB/language/global-code": ("fnGlobalObject.js", "propertyHelper.js"),
    **{folder: ("propertyHelper.js", "compareArray.js") if folder.endswith("/dstr") else ("propertyHelper.js",)
       for folder in LEXICAL if not folder.endswith("/syntax")},
    **dict.fromkeys(PARAMETERS, (DONE, "propertyHelper.js")),
    "test/built-ins/TypedArrayConstructors/internals/DefineOwnProperty":
        ("byteConversionValues.js", "compareArray.js", "deepEqual.js", "detachArrayBuffer.js",
         "nans.js", "propertyHelper.js", "testTypedArray.js"),
    "test/built-ins/TypedArrayConstructors/internals/DefineOwnProperty/BigInt": TYPED_HELPERS,
    **{p: ("detachArrayBuffer.js", "testTypedArray.js") for p in (*TYPED_INDEX, *TYPED_OWN)
       if not p.endswith(("/Set", "/GetOwnProperty"))},
    "test/built-ins/TypedArrayConstructors/internals/GetOwnProperty":
        ("compareArray.js", "detachArrayBuffer.js", "propertyHelper.js", "testTypedArray.js"),
    "test/built-ins/TypedArrayConstructors/internals/Set":
        ("byteConversionValues.js", "compareArray.js", "detachArrayBuffer.js", "nans.js", "testTypedArray.js"),
    "test/built-ins/TypedArrayConstructors/ctors/buffer-arg": ("detachArrayBuffer.js", "resizableArrayBufferUtils.js", "testTypedArray.js"),
    "test/built-ins/TypedArrayConstructors/ctors-bigint/buffer-arg": ("detachArrayBuffer.js", "testTypedArray.js"),
    **{p: ("detachArrayBuffer.js", "testTypedArray.js") for p in TYPED_GETTERS if p.endswith("/BigInt")},
    **{"test/built-ins/TypedArray/prototype/" + k: tuple(sorted((*TYPED_HELPERS, "compareArray.js", "resizableArrayBufferUtils.js")))
       for k in ("length", "byteOffset", "byteLength")},
    "test/built-ins/TypedArray/prototype/buffer": TYPED_HELPERS,
    "test/built-ins/ArrayBuffer/isView": ("isConstructor.js", "propertyHelper.js", "testTypedArray.js"),
    "test/built-ins/ArrayBuffer/prototype/byteLength": ("detachArrayBuffer.js", "propertyHelper.js"),
    "test/built-ins/SharedArrayBuffer/prototype/byteLength": ("propertyHelper.js",),
    **dict.fromkeys(VIEW_METHODS, ("byteConversionValues.js", "compareArray.js", "detachArrayBuffer.js",
                                  "isConstructor.js", "propertyHelper.js")),
    **dict.fromkeys(VIEW_GETTERS, ("propertyHelper.js", "detachArrayBuffer.js")),
    **{folder: ("isConstructor.js", "propertyHelper.js") for folder in MATH_ROUNDING},
    F16ROUND: ("isConstructor.js", "propertyHelper.js", "byteConversionValues.js"),
    FROUND: ("isConstructor.js", "propertyHelper.js"),
    BIGINT_CALL: ("isConstructor.js", "propertyHelper.js"),
    BIGINT_TEXT: ("isConstructor.js", "propertyHelper.js"),
    AS_INT_N: ("isConstructor.js", "propertyHelper.js"),
    AS_UINT_N: ("isConstructor.js", "propertyHelper.js"),
    NUMBER_CALL: ("isConstructor.js", "propertyHelper.js"),
    BOOLEAN_CALL: ("isConstructor.js", "propertyHelper.js"),
    BOOLEAN_VALUE_OF: ("isConstructor.js", "propertyHelper.js"),
    NUMBER_VALUE_OF: ("isConstructor.js", "propertyHelper.js"),
    BIGINT_VALUE_OF: ("isConstructor.js", "propertyHelper.js"),
    STRING_VALUE_OF: ("isConstructor.js", "propertyHelper.js"),
    SYMBOL_VALUE_OF: ("isConstructor.js", "propertyHelper.js"),
    BOOLEAN_TO_STRING: ("isConstructor.js", "propertyHelper.js"),
    STRING_TO_STRING: ("isConstructor.js", "propertyHelper.js"),
    SYMBOL_PRIMITIVE: ("propertyHelper.js",),
    NUMBER_FINITE: ("isConstructor.js", "propertyHelper.js"),
    NUMBER_INTEGER: ("isConstructor.js", "propertyHelper.js"),
    NUMBER_NAN: ("isConstructor.js", "propertyHelper.js"),
    NUMBER_SAFE: ("isConstructor.js", "propertyHelper.js"),
    STRING_IS_WELL_FORMED: ("isConstructor.js", "propertyHelper.js"),
    STRING_TO_WELL_FORMED: ("isConstructor.js", "propertyHelper.js"),
    STRING_AT: ("propertyHelper.js",),
    STRING_CHAR_AT: ("isConstructor.js", "propertyHelper.js"),
    STRING_CHAR_CODE_AT: ("isConstructor.js", "propertyHelper.js"),
    STRING_CODE_POINT_AT: ("isConstructor.js", "propertyHelper.js"),
    STRING_FROM_CODE_POINT: ("isConstructor.js", "propertyHelper.js"),
    STRING_ITERATOR: ("isConstructor.js", "propertyHelper.js"),
    STRING_NEXT: ("propertyHelper.js",),
    MAP_GET_OR_INSERT: ("isConstructor.js", "propertyHelper.js"),
    MAP_GET_OR_INSERT_COMPUTED: ("isConstructor.js", "propertyHelper.js"),
    MAP_HAS: ("isConstructor.js", "propertyHelper.js"),
    MAP_DELETE: ("isConstructor.js", "propertyHelper.js"),
    MAP_GET: ("isConstructor.js", "propertyHelper.js"),
    MAP_SET: ("isConstructor.js", "nans.js", "propertyHelper.js"),
    MAP_FOREACH: ("isConstructor.js", "propertyHelper.js"),
    MAP_SIZE: ("propertyHelper.js",),
    MAP_CLEAR: ("isConstructor.js", "propertyHelper.js"),
    SET_ADD: ("isConstructor.js", "nans.js", "propertyHelper.js"),
    SET_DELETE: ("isConstructor.js", "propertyHelper.js"),
    SET_HAS: ("isConstructor.js", "propertyHelper.js"),
    SET_CLEAR: ("isConstructor.js", "propertyHelper.js"),
    SET_FOREACH: ("isConstructor.js", "propertyHelper.js"),
    SET_SIZE: ("propertyHelper.js",),
    OBJECT_EXT: ("propertyHelper.js", "isConstructor.js"),
    **{p: ("propertyHelper.js", "isConstructor.js") for p in REFLECT_METHODS},
    **{p: ("compareArray.js", "isConstructor.js", "propertyHelper.js")
       + (() if p.endswith("/keys") else ("proxyTrapsHelper.js",)) for p in ENUMERATION},
    **{p: ("compareArray.js",) for p in PROXY_KEYS},
    **{p: ("compareArray.js", "isConstructor.js", "propertyHelper.js") for p in OWN_KEYS},
    "test/built-ins/Object/getOwnPropertyDescriptors":
        ("compareArray.js", "isConstructor.js", "propertyHelper.js", "proxyTrapsHelper.js"),
    "test/built-ins/Reflect/getOwnPropertyDescriptor": ("propertyHelper.js", "compareArray.js", "isConstructor.js"),
    "test/built-ins/Object/getOwnPropertyDescriptor": ("propertyHelper.js", "isConstructor.js"),
    "test/built-ins/Object/defineProperties":
        ("propertyHelper.js", "isConstructor.js", "compareArray.js", "resizableArrayBufferUtils.js"),
    "test/built-ins/Object/create": ("propertyHelper.js", "isConstructor.js"),
    "test/built-ins/Reflect/defineProperty": ("propertyHelper.js", "isConstructor.js"),
    "test/built-ins/Object/defineProperty":
        ("propertyHelper.js", "isConstructor.js", "compareArray.js", "resizableArrayBufferUtils.js"),
    REFLECT_EXT: ("propertyHelper.js", "isConstructor.js"),
    IN: (DONE,),
    ELEMENTS: ("compareArray.js", "propertyHelper.js"),
    SIMPLE: ("propertyHelper.js",),
    DATE: ("propertyHelper.js",),
    WITH: ("propertyHelper.js", "compareArray.js", "proxyTrapsHelper.js"),
}
SYNTAX = {
    "test/language/directive-prologue": "5a8c4ea9e22611bba3d8aa6205580076bf7ecf242e9560a10eb6b81d1a3d0673",
    "test/language/asi": "d60f743abb705ecf13308285cce19f4197bbbfa78d5e6ba4f77e20957fd7ac06",
    "test/language/line-terminators": "c419f5cfd8493af4721c6257cb12f4aac1c732f074243a87ceceb354e6e398a9",
}
NAMESPACES = {
    "test/language/module-code/namespace": "c115df1b4867785d8647000a8c76afbc6a2e5a55539fcf3e979c0b1748db2a64",
    "test/language/module-code/namespace/internals": "a40aacd5590194c53e5d47a5cf8dc23c6a70cd28358897b79a7c3e32bc83cb66",
}
STRING_LITERALS = "test/language/literals/string"
PINS = {
    STRING_LITERALS: "76a6de12a4f0e11c91f86968e8d6dc4fe8bb78306c6c212d0162ef9faf60632b",
    **NAMESPACES,
    **{p: pin for p, (pin, _) in resource_tests.RESOURCES.items()},
    GENERATOR_ENTRY: "36240ab2026f98734bbcd5027b8ad0d6716a11d75e02ab358f48ffa32a0b6846",
    ITERATOR_LOOPS: "53d5b224cb9dd35c0f5fb0d75f77d0cf05d386fddce2e14463971c6aa77d73cf",
    **IDENTIFIERS,
    **LEXICAL,
    **SCOPE,
    **LOCALS,
    **ARGUMENT_GROUPS,
    **GENERATOR_GROUPS,
    **OWNERSHIP,
    **BLOCK,
    **PARAMETERS,
    **SYNTAX,
    **REFLECT_METHODS,
    **PUBLIC_DEFINE,
    **ENUMERATION,
    **PROXY_KEYS,
    **OWN_KEYS,
    **OWN_DESCRIPTORS,
    **BATCH,
    **PUBLIC_LOOKUP,
    **TYPED_GETTERS,
    **TYPED_CONSTRUCTORS,
    **TYPED_INDEX,
    **TYPED_OWN,
    **TYPED_DEFINE,
    **VIEW_METHODS,
    VIEW_GETTERS[0]: "7e36346bbfd609296c545168ce6c2688683263a275c6fe0a08b6c55397fdcce2",
    VIEW_GETTERS[1]: "bd926eb1728c5e64d26469dd22c7afd384e013d2256c855a70183c7b83dd61ad",
    VIEW_GETTERS[2]: "702c3c640f5b096df1e9c1555b99b1e2f74ca1c71471ebb54831019c05b2969c",
    **MATH_ROUNDING,
    **MATH_CASTS,
    **BIGINT_OPERATORS,
    BIGINT_TEXT: "636806d05b4267ec5a3c940804c5c5ee31ba107978435785b9494bee3942af09",
    BIGINT_CALL: "bb49529293b3701c396e082280ff6e978d887add36e4cf5b9e97dfbaff3dce1d",
    AS_INT_N: "ccba698b439e5c06c82c07768e0f9ae02762e82d8642172b63c5d9232ab526b6",
    AS_UINT_N: "57961b24fd92fdba523b1447c64460a47fc0f979a0fcaed7e6af6acbb3e3ce9e",
    NUMBER_CALL: "eb7c161a46ea25153dc568f57043b54ace621b9569ea90777a056bc2da2ca971",
    BOOLEAN_CALL: "12fac05b559f566f408bb4c95db951a4ab554ec1f0474fb40a443be567d32918",
    BOOLEAN_VALUE_OF: "f0dd5a34458480178b2ac7f1d09415e6c21c6a7cd2e0473f2aba0a21b3010a69",
    NUMBER_VALUE_OF: "9309146a029e694127a8a2d8c1eacf5833b113b77f33a89ca812142ed3b4cf7a",
    BIGINT_VALUE_OF: "939f7a8ff3e433f957f4323c53d5bd475d26a058f06bc17ffd786c6387098954",
    STRING_VALUE_OF: "67e2fa08bfc7716041327bed01968d795873957de0f6663df06f0a31371af078",
    SYMBOL_VALUE_OF: "960f62337cd042fdf427942a213818d10c8982717ab57da8108fa88e12fdf44c",
    BOOLEAN_TO_STRING: "bd59b015499c015f3f23f66d03834ba12bc2161e2627d4a842581099c18fc3b4",
    STRING_TO_STRING: "4f5ec34df8ac8e74646b7eaa606eee9db5eee5d7494b6b4b673076456d3dac47",
    SYMBOL_PRIMITIVE: "c51942ae1c4fa577905190768bce73d61622d25ed483882f4e83899f878d8a46",
    NUMBER_FINITE: "e246b9bb4b894a76ae110f72e367b08b486108f306c734d0af413b4f5c048107",
    NUMBER_INTEGER: "3b95632db13aec7e94199ca9df09f0751f3b923c91f55e8343202cbc53d9a723",
    NUMBER_NAN: "7f6eac92aaa73e4e66b27156b2160ee3dbc0cffa5c78a86f36a596764f5d2c79",
    NUMBER_SAFE: "e48d55b56814e755d9a6b80d13235a12692d2ea5e680ae9a237ef841d81f9b9e",
    STRING_IS_WELL_FORMED: "da72c9b48d2162a023019b03cb9958560a074d4ded7f4587d1a1ae64c437d784",
    STRING_TO_WELL_FORMED: "bd0fd44a0de9da340f2d011f174957028163258520063601ba300995d00982ce",
    STRING_AT: "35f1dcc521e4dfd10ba35219289d448f64bbc0514b1d1b337cfa838a2b114234",
    STRING_CHAR_AT: "a9c7885692328a90dc4aa767c8a23779544d25949c256af4d71eec5eb79883a4",
    STRING_CHAR_CODE_AT: "74ffa8efedd7220bd7dc59080b830f686baece963a488a3c4b1e41d7ea658acb",
    STRING_CODE_POINT_AT: "32a84ab8c975a43577b705821640ee963c659f562d0741312441e857433de1d0",
    STRING_FROM_CODE_POINT: "66d585acbdf12a3731cd2349400fd712f3b7738efba18533766a37b144ab8a3a",
    STRING_ITERATOR: "2b67bb2e7ba958ed487c71dfda1855a60b2afdeee3a4cb84b140a0be3344d06e",
    STRING_NEXT: "693e2d1ca39ca0ac299afb1cfee3ee8d85735bf9596d16ce79a84e20e76c317c",
    MAP_GET_OR_INSERT: "b921d615b85de2bf6278a2296ef35b48ea511b01112d157abe09387f9882e900",
    MAP_GET_OR_INSERT_COMPUTED: "a251528dc80b1fd8f454540b294dab264c89a313df0bea03c7d9cb57a9bdf293",
    MAP_HAS: "a6a24556a2b8e9d6cd521c2c035f2dc9151f88edd518f7d1bf632a728e140b59",
    MAP_DELETE: "0759f6eb28d6b3c4ada0705c31d095e75d8e0553b7a99072fa350c15c25d8a96",
    MAP_GET: "bba1c9ce5ac53a8dfeec8de81e0f8b8c9f74baa31d6503336bcf5341577d4ec9",
    MAP_SET: "459b5609daf683ae31febbd3fcfc968e817e9c18a90965e4e243aaa80c91d4eb",
    MAP_FOREACH: "319f015a8a24fbc17f9bb5e0497bc43b563e1b00d3c48a19168f664608d0f8e3",
    MAP_SIZE: "5f231eb71f8814573f465cbb826998c9fa309883c629ef731ce4b8ba55b47480",
    MAP_CLEAR: "81f2051e7bd8ed42c0e7a11e7fb074305f1e46dff76a6802bfcf76195724feb2",
    SET_ADD: "c5ce2e004ed9522d36f8cea6ebd47a9611095c84157e884d8e4c684c3ba90487",
    SET_DELETE: "7964b6b1868a16240c6f96e7c01370dcb3084a29445db667fa5e71e3029430c5",
    SET_HAS: "5a01495efcbcd10b292baf559f56c07099d0f850e080612941b95274beebeadb",
    SET_CLEAR: "e96a76bdf116f5ce7e49bb5654bef860d5193dc047c26472f6d549451c31a702",
    SET_FOREACH: "aa1d2fc8ed618955df49cf13b7ef4ebdc0f6704d6413b8c4bc0a34c3f3edb2f1",
    SET_SIZE: "3b11e2f187477494678fcf213a6efe20bdd2ebe2077689c480c1d2e8bb8562c0",
    LT: "1d59afdeb79bdd98270010e39f3ea010151ccf13fd84eb7010bce753084ddac8",
    GT: "2722f4ffbabaafe0ce1893f52e0e002476eecaba1a400cda96d887440b6908bc",
    LE: "651397e18721e740d6f5537a9525019ffb30901130974d603198b6035f75c84e",
    GE: "0adc847edd888db3df8a0470a512fb77f8350cac04f02da7db0bc24ad8661acb",
    REL: "eada2c1389db3e00cd681da6951cb39bbc92c9261626dedc5bebe1f9c5510536",
    EQ: "5f11398ab3fd62d803c4f7f956d6bce0c2e9ddeb8c51f4b675cee14bbc522427",
    NE: "838c88e15d605c7f591d7c2af6a6e1daf62b5d8cbb30f4f60a8da979abbb47bd",
    STRICT_EQ: "57729ea8229581ad90103de4e2f183a066026d9abdecd596173d78169322b4c9",
    STRICT_NE: "f5533eaed1cc13519665211521899488f2ebf17a2b8266089f43b08f5a476c04",
    WEB_EQ: "da30cb9d8937e993cb352553b27e7a48a92d26a5be183112dade77cfe8f1696b",
    WEB_NE: "1350f5859ed1f41be345f3e0660d6eb9c35a612f8a585418b7b2c6e5f201d952",
    WEB_STRICT_EQ: "2ce26282f57a01f2f3e0525f0e621e456a86d6b80fe30c1783257c5e5f8707f1",
    WEB_STRICT_NE: "7d82bafef346b4e0e44fad19d8d0aa3f0c99fb3496b2c25b71d670b89c021be5",
    OBJECT_EXT: "c2eacc3fbb1aebc143b1de99e475729016e8adaf156a08880002b98f0d66acf2",
    REFLECT_EXT: "f1aa71d3211d93efd2524a1e05a0c373ab7d34f136b4f410bfaa7f7d6889433d",
    PROXY_EXT: "e3e03837fab379e5868a70fd45b703dfac4fef8990aa17502efd75fb9c28e9aa",
    ELEMENTS: "0f73a1a8d73fdbd71d0217338b3e16324c8bbf32f37ff11700ea6d97ed34e46a",
    NONEXTENSIBLE: "0565748d4304c8467524c54f2531cd30e8b61b320607a816620c1cbade0bcdae",
    IN: "5090892029ef0576705dee15e2a023b4c6ccd0b38697fb3910f22521ba171cdd",
    LOGICAL: "7d2e875def8df27d91577923d3187042e8cac9a7fca27a1e4bd56104b7e70a66",
    SIMPLE: "ee634783f211641faa1e87d85561f7c7d666b58c30973ac0181ae9ee652a392b",
    ANNEX: "84d0a37cf6bd000093444c959d85679a8121ccfb07d7a6968f0c45d9855f3aa9",
    TYPEOF: "5d95d5e840542e3c793ef1f7018131acdedcc909ecaf0ddd53b17dbcdc025300",
    WEB_TYPEOF: "83c17e3448ab9e489417efb3953a66da32a13605687c059fc76526d37e6c54f6",
    DATE: "af2beaaef0d975d00ba652ef226b6a2c8062efc3781d2288a108568f2e8a5631",
    ACCESS: "673f12f5ab0d2069eb84b78936df4331a8569da7a5cdf1c053acb731666edb50",
    DELETE: "c0616133ba0ea94d65a0bd432605fe89483277ef9355e6891143ccd203ff2927",
    WITH: "df0a1a6788641e4bf979bc60f1a9974a3c4f39fe2f23553f9dcf7b0dd2c300d5",
    SUPER: "dd2ec593d94294681dc7b9190c01655c9e6dbf8edd1239969fc74271f902483d",
}
LABELS = {LT: "<", GT: ">", LE: "<=", GE: ">=",
          REL: "relational",
          EQ: "==", NE: "!=", STRICT_EQ: "===", STRICT_NE: "!==",
          WEB_EQ: "Annex B ==", WEB_NE: "Annex B !=", WEB_STRICT_EQ: "Annex B ===", WEB_STRICT_NE: "Annex B !==",
          LOGICAL: "logical assignment", SIMPLE: "simple assignment", ANNEX: "Annex B logical assignment",
          OBJECT_EXT: "Object.isExtensible", REFLECT_EXT: "Reflect.isExtensible", PROXY_EXT: "Proxy [[IsExtensible]]",
          TYPEOF: "typeof", WEB_TYPEOF: "Annex B typeof",
          DATE: "Date.prototype[Symbol.toPrimitive]", ACCESS: "property accessors",
          DELETE: "delete", WITH: "with", SUPER: "super property", IN: "in", ELEMENTS: "class elements",
          NONEXTENSIBLE: "Stage 3 nonextensible-applies-to-private"}
DESCRIPTOR_FOLDERS = PUBLIC_DEFINE.keys() | PUBLIC_LOOKUP.keys() | BATCH.keys() | OWN_KEYS.keys() | ENUMERATION.keys() | PROXY_KEYS.keys() | OWN_DESCRIPTORS.keys() | OWNERSHIP.keys()
LABELS.update({folder: folder.removeprefix("test/built-ins/").replace("/", ".") for folder in PINS
               if folder in VIEWS or folder in GENERATOR_GROUPS or folder in REFLECT_METHODS or folder in DESCRIPTOR_FOLDERS
               or folder.startswith(("test/built-ins/Map/", "test/built-ins/Set/", "test/built-ins/Number/",
                                     "test/built-ins/String/", "test/built-ins/StringIteratorPrototype/",
                                     "test/built-ins/BigInt/", "test/built-ins/Boolean/", "test/built-ins/Symbol/"))})
LABELS.update({folder: "Math." + folder.rsplit("/", 1)[1] for folder in MATH_ROUNDING | MATH_CASTS})
LABELS.update({NUMBER_CALL: "Number", BOOLEAN_CALL: "Boolean", BIGINT_CALL: "BigInt"})
LABELS.update({folder: "BigInt " + folder.rsplit("/", 1)[1] for folder in BIGINT_OPERATORS})
LABELS[SYMBOL_PRIMITIVE] = "Symbol.prototype[Symbol.toPrimitive]"
LABELS.update({folder: folder.removeprefix("test/language/") for folder in ARGUMENT_GROUPS | SYNTAX | PARAMETERS | IDENTIFIERS | LEXICAL})
LABELS.update({p: p.removeprefix("test/").replace("language/", "") for p in SCOPE})
LABELS["test/language/eval-code/direct"] = "direct eval bindings"
LABELS["test/language/expressions"] = "function expression names"
LABELS.update({p: p.removeprefix("test/").removeprefix("language/") for p in BLOCK})
LABELS.update({p: p.removeprefix("test/").removeprefix("language/") for p in resource_tests.RESOURCES})
LABELS[GENERATOR_ENTRY] = "generator default parameters and prototype"
LABELS[ITERATOR_LOOPS] = "for-of iterator protocol"
LABELS["test/language/statements"] = "declaration properties"
LABELS.update({folder: folder.removeprefix("test/language/module-code/") for folder in NAMESPACES})
LABELS[STRING_LITERALS] = "string literals"
GROUPS = {"literals": (STRING_LITERALS,), "namespaces": tuple(NAMESPACES), "ownership": tuple(OWNERSHIP),
          "arguments": tuple(ARGUMENT_GROUPS), "iterators": (ITERATOR_LOOPS,),
          "disposal": tuple(resource_tests.RESOURCES),
          "disposal-builtins": tuple(p for p in resource_tests.RESOURCES if p.startswith("test/built-ins/")),
          "generators": tuple(GENERATOR_GROUPS), "generatorEntry": (GENERATOR_ENTRY,),
          "block": ("test/language/statements/block", *BLOCK),
          "locals": tuple(LOCALS), "scope": tuple(SCOPE), "identifiers": tuple(IDENTIFIERS), "lexical": tuple(LEXICAL),
          "directives": tuple(SYNTAX), "reflect": tuple(REFLECT_METHODS), "typed-own": tuple(TYPED_OWN),
          "typed-define": tuple(TYPED_DEFINE), "public-define": tuple(PUBLIC_DEFINE),
          "enumeration": tuple(ENUMERATION), "parameters": tuple(PARAMETERS),
          "proxy-keys": tuple(PROXY_KEYS), "own-keys": tuple(OWN_KEYS), "own-descriptors": tuple(OWN_DESCRIPTORS),
          "public-lookup": tuple(PUBLIC_LOOKUP), "define-properties": tuple(BATCH),
          "typed-index": tuple(TYPED_INDEX), "typed-create": tuple(TYPED_CONSTRUCTORS), "typed-views": tuple(TYPED_GETTERS),
          "views": VIEW_GETTERS, "view-access": tuple(VIEW_METHODS),
          "collections": (MAP_GET, MAP_HAS, MAP_SET, MAP_DELETE, MAP_CLEAR, MAP_SIZE,
                          SET_HAS, SET_ADD, SET_DELETE, SET_CLEAR, SET_SIZE),
          "forEach": (MAP_FOREACH, SET_FOREACH),
          "strings": (STRING_IS_WELL_FORMED, STRING_TO_WELL_FORMED),
          "number-predicates": (NUMBER_FINITE, NUMBER_INTEGER, NUMBER_NAN, NUMBER_SAFE),
          "primitive-receivers": (BOOLEAN_VALUE_OF, NUMBER_VALUE_OF, BIGINT_VALUE_OF, STRING_VALUE_OF, SYMBOL_VALUE_OF,
                                  BOOLEAN_TO_STRING, STRING_TO_STRING, SYMBOL_PRIMITIVE),
          "wrapper-constructors": (NUMBER_CALL, BOOLEAN_CALL),
          "math-rounding": tuple(MATH_ROUNDING),
          "math-f16round": (F16ROUND,), "math-fround": (FROUND,),
          "bigint-format": (BIGINT_TEXT,),
          "decimal-integers": (NUMBER_CALL, BIGINT_CALL, BIGINT_TEXT),
          "bigint-operators": tuple(BIGINT_OPERATORS),
          "bigint-conversions": (BIGINT_CALL, AS_INT_N, AS_UINT_N),
          "access": (STRING_AT, STRING_CHAR_AT, STRING_CHAR_CODE_AT, STRING_CODE_POINT_AT),
          "codePoints": (STRING_CODE_POINT_AT, STRING_FROM_CODE_POINT, STRING_ITERATOR, STRING_NEXT),
          "upsert": (MAP_GET_OR_INSERT, MAP_GET_OR_INSERT_COMPUTED),
          "order": (LT, GT, LE, GE, REL),
          "equality": (EQ, NE, STRICT_EQ, STRICT_NE),
          "assignment": (LOGICAL, SIMPLE), "typeof": (TYPEOF,), "keys": (DATE, ACCESS),
          "delete": (DELETE,), "with": (WITH,), "super": (SUPER,), "in": (IN,), "private": (IN, ELEMENTS),
          "nonextensible": (NONEXTENSIBLE,), "extensible": (OBJECT_EXT, REFLECT_EXT, PROXY_EXT)}
ANNEX_GROUPS = {"assignment": (ANNEX,), "typeof": (WEB_TYPEOF,),
                "equality": (WEB_EQ, WEB_NE, WEB_STRICT_EQ, WEB_STRICT_NE)}
WEB_FOLDERS = tuple(folder for group in ANNEX_GROUPS.values() for folder in group)
# Use the shell's own IsHTMLDDA object, if it provides one. A JS object
# with a valueOf or toString method would not have the required behaviour.
WEB = """var $262 = {IsHTMLDDA: createIsHTMLDDA()};"""


# The Test262 host hook must really detach the same buffer. Never
# substitute a fresh buffer or skip the postcondition.
# A cross-realm detachment needs both host hooks in the same script.
DETACH = """globalThis.$262 = {
    ...globalThis.$262,
    detachArrayBuffer(buffer) {
        if (typeof globalThis.detachArrayBuffer === "function") globalThis.detachArrayBuffer(buffer);
        else if (typeof buffer.transfer === "function") buffer.transfer();
        else if (typeof structuredClone === "function") structuredClone(buffer, { transfer: [buffer] });
        else throw new Error("no host detach operation");
        try { new DataView(buffer); }
        catch (e) { if (e instanceof TypeError) return; throw e; }
        throw new Error("the host did not detach the buffer");
    }
};
"""

def helper_script(name, code):
    # The resize helper exports const bindings, including ctors. An eval
    # would hide them. Include it in the Script after any strict directive.
    # Other harness code runs in global scope outside the strict test body.
    if name == "resizableArrayBufferUtils.js":
        return code + "\n"
    return "(0, eval)(" + json.dumps(code) + ");\n"


def inputs(root, folder):
    tests = sorted({path for pattern in SELECT.get(folder, ("*.js",)) for path in (root / folder).glob(pattern)})
    helpers = ["sta.js", "assert.js", *HELPERS.get(folder, ())]
    paths = [root / "harness" / name for name in helpers] + tests
    digest = hashlib.sha256()
    data = []
    for path in paths:
        raw = path.read_bytes()
        digest.update(path.relative_to(root).as_posix().encode() + b"\0" + raw + b"\0")
        data.append(raw.decode("utf-8"))
    if digest.hexdigest() != PINS[folder]:
        raise ValueError(f"expected unmodified {folder} and harness files at Test262 {REVISION}")
    for source in data[len(helpers):]:
        if ("nonextensible-applies-to-private" in source) != (folder == NONEXTENSIBLE):
            raise ValueError("keep the proposal tests separate from released language features")
    scripts = {name: helper_script(name, code) for name, code in zip(helpers, data)}
    if folder in WEB_FOLDERS:
        scripts["web"] = "(0, eval)(" + json.dumps(WEB) + ");\n"
    return scripts, dict(zip((p.name for p in tests), data[len(helpers):], strict=True))


def shell(engine, file, flags=()):
    r = subprocess.run([engine, *flags, str(file)], capture_output=True, text=True, timeout=20)
    if r.returncode:
        raise ValueError(f"{engine} exited {r.returncode} running {file.name}: {(r.stderr or r.stdout)[:600]}")
    return r.stdout.strip()


def module_results(engine, sources):
    """Use actual module source files for the generated identifier tests
    and pinned parse negatives. None of these modules has imports or
    a body that can throw a runtime SyntaxError."""
    fixture = Path(__file__).with_name("identifiermodule-cases.js").read_text(encoding="utf-8")
    answers = []
    with TemporaryDirectory(dir=TARGET) as tmp:
        directory = Path(tmp)
        for start in range(0, len(sources), 128):
            urls = []
            for number, body in enumerate(sources[start:start + 128], start):
                name = f"name-{number}.mjs"
                (directory / name).write_bytes(body.encode("utf-8"))
                urls.append("./" + name)
            script = directory / "driver.js"
            script.write_text(fixture + f"""
const output = typeof print === "function" ? print : console.log;
const probe = url => identifiermoduleCase(url).catch(error => ["error", String(error)]);
Promise.all({json.dumps(urls)}.map(probe)).then(rows => output(JSON.stringify(rows)));
""", encoding="utf-8")
            result = json.loads(shell(engine, script))
            if not isinstance(result, list) or len(result) != len(urls):
                raise ValueError(f"{engine}: expected one result per module")
            answers.extend(result)
    return answers


def module_negative(source):
    if re.findall(r"^flags: (.+)$", source, re.M) != ["[module]"]:
        return False
    if ("negative:\n  phase: parse\n  type: SyntaxError" not in source
            or "$DONOTEVALUATE();" not in source or "includes:" in source):
        raise ValueError("expected a module parse negative with a sentinel")
    return True


def asynchronous(source):
    return re.findall(r"^flags: (.+)$", source, re.M) in (["[async]"], ["[generated, async]"], ["[noStrict, async]"])


def raw_negative(source):
    # The five raw directive tests use a literal throw in place of a
    # harness sentinel. A successful parse would reach that throw first.
    if not re.findall(r"^flags: \[raw\]$", source, re.M):
        return False
    if ('throw "Test262: This statement should not be evaluated.";' not in source
            or "negative:\n  phase: parse\n  type: SyntaxError" not in source):
        raise ValueError("unrecognized raw test")
    return True


def global_exception(source):
    # A new eval environment could mask collisions with the global lexical
    # record. Require each of these tests to remain an actual Script.
    statement = source.partition("---*/")[2].strip()
    if "negative:\n  phase: runtime\n  type: ReferenceError" in source:
        switch_declarations = ("class x {}", "const x = 1;", "function * x() {}",
                               "async function x() {}", "async function * x() {}")
        if statement in (f"switch (0) {{ default: {decl} }}\nx;" for decl in switch_declarations):
            return "ReferenceError"
        if statement not in ("x; let x;", "x; const x = 1;", "let x = x + 1;", "const x = x + 1;",
                             "{\n  x; using x = null;\n}", "{\n  using x = x + 1;\n}"):
            raise ValueError("unreviewed global ReferenceError test")
        return "ReferenceError"
    if "negative:\n  phase: runtime\n  type: SyntaxError" in source:
        lines = [s for s in statement.splitlines() if s and not s.startswith("//")]
        if lines != ["let x;", "eval('var x;');"]:
            raise ValueError("unreviewed global SyntaxError test")
        return "SyntaxError"
    return None


def exception_result(status, stdout, stderr, expected):
    # A parse error cannot reach the marker. Require the uncaught
    # exception's class in the diagnostic, including a shell's location.
    errors = re.findall(r"^(?:.*:\d+:\d+ )?([a-zA-Z]*Error):", stderr, re.M)
    if status > 0 and stdout.strip() == "running" and errors == [expected]:
        return "ok"
    detail = (stderr or stdout)[-400:].strip()
    return f"expected a runtime {expected}, exit {status}: {detail}"


def test_source(source, strict, *, node=False, harness="", done=None, fresh=False):
    """Run positive tests as Scripts. Eval would make a global var deletable.

    Global lexical errors need a runtime marker and an uncaught diagnostic.
    Node can check a parse negative directly with vm.Script.
    Other negatives use indirect eval to catch the exception.
    Parse negatives have a sentinel which fails if execution starts.
    The line terminator tests instead require a runtime Test262Error.
    """
    if module_negative(source):
        raise ValueError("a module cannot run as a script")
    raw = raw_negative(source)
    if raw:
        if strict:
            raise ValueError("a raw test must run verbatim")
        harness = ""
    parse = "negative:\n  phase: parse\n  type: SyntaxError" in source
    runtime = "negative:\n  phase: runtime\n  type: Test262Error" in source
    global_error = global_exception(source)
    negative = parse or runtime or global_error is not None
    if (source.count("negative:") != int(negative) or (parse and not raw and "$DONOTEVALUATE();" not in source)
            or (runtime and "throw new Test262Error();" not in source)):
        raise ValueError("unrecognized negative test")
    expected = "SyntaxError" if parse else "Test262Error"
    directive = '"use strict";\n' if strict else ""
    if asynchronous(source):
        if not done or negative:
            raise ValueError("async tests require a pinned completion handler and a positive script")
        # A pending promise can leave the shell with status zero. Require
        # exactly one message from $DONE, never a synchronous pass marker.
        if node:
            harness += "globalThis.print = text => console.log(text);\n"
        program = directive + harness + done + source
    elif global_error:
        started = ';(typeof print === "function" ? print : console.log)("running");\n'
        program = directive + harness + started + source
    elif not negative:
        program = directive + harness + source + '\n;(typeof print === "function" ? print : console.log)("ok");\n'
    if not negative or global_error:
        if node and fresh:
            # Some descriptor tests install inherited fields on Object.prototype
            # or make Array.prototype[0] non-writable. Sharing those objects
            # with Node can break stdout or async_hooks after the assertions.
            # The realm factory lives on the host global. Make it
            # available in this separate Script only when requested.
            realm = ", $262: globalThis.$262" if "$262.createRealm()" in source else ""
            context = "{__proto__: null, print: console.log" + realm + "}"
            return f'require("node:vm").runInNewContext({json.dumps(program)}, {context});\n'
        return f'require("node:vm").runInThisContext({json.dumps(program)});\n' if node else program
    if node and parse:
        # Script and indirect eval have different grammars. Compile
        # without executing anything, even on a false acceptance.
        return f"""
const {{ Script }} = require("node:vm");
try {{
  new Script({json.dumps(directive + source)});
  console.log("expected SyntaxError");
}} catch (error) {{
  console.log(error instanceof SyntaxError ? "ok" : "unexpected " + String(error));
}}
"""
    return harness + f"""
(function () {{
  const write = typeof print === "function" ? print : console.log;
  try {{
    (0, eval)({json.dumps(directive + source)});
    write("expected {expected}");
  }} catch (error) {{
    write(error instanceof {expected} ? "ok" : "unexpected " + String(error));
  }}
}})();
"""


def modes(source):
    flags = re.findall(r"^flags: (.+)$", source, re.M)
    if flags == ["[raw]"] and raw_negative(source):
        return [False]
    if flags in (["[onlyStrict]"], ["[generated, onlyStrict]"]):
        return [True]
    if flags in (["[noStrict]"], ["[generated, noStrict]"], ["[noStrict, async]"]):
        return [False]
    if flags not in ([], ["[generated]"]) and not asynchronous(source):
        raise ValueError(f"unrecognized flags {flags}")
    return [False, True]


def script_mode(engine, directory, *, fresh=False):
    # Don't infer a shell's capabilities from the executable's filename.
    probe = Path(directory) / "script-mode.js"
    probe.write_text("""
const write = typeof print === "function" ? print : console.log;
if (typeof process === "object" && process.versions && process.versions.node && typeof require === "function") write("node");
else if (this === globalThis) write("script");
""", encoding="utf-8")
    mode = shell(engine, probe)
    if mode not in ("node", "script"):
        raise ValueError(f"no script runner for {engine}")
    node = mode == "node"
    # Both indirect eval and a module wrapper can silently give a test
    # different deletion semantics. Check our runner before scoring it.
    check = "var scriptGlobal = 1; if (this !== globalThis || this.scriptGlobal !== 1 || delete scriptGlobal) throw 0;"
    probe.write_text(test_source(check, False, node=node, fresh=fresh), encoding="utf-8")
    if shell(engine, probe) != "ok":
        raise ValueError(f"global variable check failed for {engine}")
    return node


def includes(source, scripts, folder):
    lines = re.findall(r"^includes: (.+)$", source, re.M)
    if not lines:
        return ""
    if len(lines) != 1 or not re.fullmatch(r"\[[\w.]+(?:, [\w.]+)*\]", lines[0]):
        raise ValueError(f"unrecognized includes {lines}")
    names = lines[0][1:-1].split(", ")
    if len(set(names)) != len(names) or not set(names) <= set(HELPERS.get(folder, ())):
        raise ValueError(f"unrecognized helpers {names}")
    return "".join(scripts[name] for name in names)


def script_hook(engine, directory, node):
    """Run successive Test262 scripts in the same global environment.

    These cases inspect a pre-existing global descriptor. Indirect eval
    would create deletable var bindings and a fresh lexical environment.
    """
    flags = []
    probe = Path(directory) / "script-hook.js"
    if node:
        call = 'require("node:vm").runInThisContext(text)'
    else:
        probe.write_text("""
(typeof print === "function" ? print : console.log)(
  typeof evaluate === "function" ? "evaluate" : typeof __loadScript === "function" ? "loader" : "unknown");
""", encoding="utf-8")
        mode = shell(engine, probe)
        if mode == "evaluate":
            call = "evaluate(text)"
        elif mode == "loader":
            flags = ["--std"]
            call = "std.evalScript(text)"
        else:
            return None
    hook = "globalThis.$262 = { evalScript(text) { return " + call + "; } };\n"
    check = """
$262.evalScript("var fromScript = 3; let kept = fromScript + 1;");
if ($262.evalScript("kept + 1") !== 5 || globalThis.fromScript !== 3 || delete fromScript) throw 0;
"""
    probe.write_text(hook + test_source(check, False, node=node), encoding="utf-8")
    if shell(engine, probe, flags) != "ok":
        raise ValueError(f"global script hook check failed for {engine}")
    return hook, flags


def realm_prelude(engine, directory, node, *, fresh=False):
    """Require distinct intrinsics before using a shell's realm factory."""
    probe = Path(directory) / "realm.js"
    if node:
        factory = 'require("node:vm").runInNewContext("globalThis")'
    else:
        probe.write_text('(typeof print === "function" ? print : console.log)(typeof newGlobal);\n', encoding="utf-8")
        if shell(engine, probe) != "function":
            return None
        factory = "newGlobal()"
    prelude = "globalThis.$262 = { createRealm() { return { global: " + factory + " }; } };\n"
    check = """var other = $262.createRealm().global;
if (other === globalThis) throw 0;
for (var key of ["Proxy", "TypeError", "String", "Boolean", "Number", "BigInt", "Symbol"]) {
    if (typeof other[key] !== "function" || other[key] === globalThis[key]) throw 0;
}"""
    probe.write_text(prelude + test_source(check, False, node=node, fresh=fresh), encoding="utf-8")
    if shell(engine, probe) != "ok":
        raise ValueError(f"separate realm check failed for {engine}")
    return prelude


def view_capabilities(engine, directory):
    probe = Path(directory) / "data-view-features.js"
    probe.write_text("""
const write = typeof print === "function" ? print : console.log;
write(JSON.stringify({
  detach: typeof detachArrayBuffer === "function" || typeof structuredClone === "function" ||
          typeof ArrayBuffer.prototype.transfer === "function",
  resize: typeof ArrayBuffer.prototype.resize === "function",
  shared: typeof SharedArrayBuffer === "function",
  immutable: typeof ArrayBuffer.prototype.transferToImmutable === "function",
  getFloat16: typeof DataView.prototype.getFloat16 === "function",
  setFloat16: typeof DataView.prototype.setFloat16 === "function",
}));
""", encoding="utf-8")
    return json.loads(shell(engine, probe))


def view_requirements(folder, source):
    if "detachArrayBuffer.js" in source:
        yield "detach"
    if folder.endswith(("getFloat16", "setFloat16")):
        yield folder.rsplit("/", 1)[1]
    names = re.findall(r"^features: \[([^\]]*)\]$", source, re.M)
    tags = set(names[0].split(", ")) if names else set()
    for tag, need in (("resizable-arraybuffer", "resize"), ("SharedArrayBuffer", "shared"),
                      ("immutable-arraybuffer", "immutable")):
        if tag in tags:
            yield need


def run_group(engine, folder, scripts, tests):
    harness = scripts["sta.js"] + scripts["assert.js"] + scripts.get("web", "")
    failed = defaultdict(list)
    unsupported = {}
    count = 0
    with TemporaryDirectory(dir=TARGET) as directory:
        fresh = folder in DESCRIPTOR_FOLDERS
        node = script_mode(engine, directory, fresh=fresh)
        uses_buffers = folder in VIEWS or folder in ("test/built-ins/Object/defineProperty", "test/built-ins/Object/defineProperties")
        features = view_capabilities(engine, directory) if uses_buffers else {}
        hook = script_hook(engine, directory, node) if any("$262.evalScript(" in t for t in tests.values()) else None
        modules = folder in resource_tests.RESOURCES or folder in NAMESPACES
        fixtures = resource_tests.fixtures(tests) if modules else set()
        for name, source in tests.items():
            if name in fixtures:
                continue
            positive = modules and resource_tests.module(source)
            if folder in NAMESPACES and not positive:
                raise ValueError(f"expected a namespace module in {name}")
            if positive:
                extra = includes(source, scripts, folder)
                # A missing import must never pick up a previous test's entry point.
                with TemporaryDirectory(dir=directory) as graph:
                    error = resource_tests.run_module(engine, graph, node, source, harness + extra,
                                                      scripts.get(DONE), {k: tests[k] for k in fixtures},
                                                      entry=name if folder in NAMESPACES else "case.mjs")
                count += 1
                if error:
                    failed[name, error].append("module")
                continue
            if module_negative(source):
                result, = module_results(engine, [source])
                count += 1
                if result != ["syntax"]:
                    failed[name, f"expected a module syntax error, got {result}"].append("module")
                continue
            extra = includes(source, scripts, folder)
            prelude = ""
            flags = []
            if "$262.evalScript(" in source:
                if folder != "test/annexB/language/global-code":
                    raise ValueError("review this use of evalScript")
                if hook is None:
                    unsupported[name] = len(modes(source)), "evaluation of successive global scripts"
                    continue
                prelude, flags = hook
            needs = view_requirements(folder, source) if uses_buffers else ()
            missing = ", ".join(key for key in needs if not features[key])
            if missing:
                unsupported[name] = len(modes(source)), f"buffer or view capability {missing}"
                continue
            if "detachArrayBuffer.js" in source:
                if folder not in VIEWS:
                    raise ValueError("review the Test262 host hooks for this test")
                extra = DETACH + extra
            if "$262.createRealm()" in source:
                prelude = realm_prelude(engine, directory, node, fresh=fresh)
                if prelude is None:
                    unsupported[name] = len(modes(source)), "a separate realm"
                    continue
                if not node:
                    # The strict directive must still be the first statement.
                    extra, prelude = prelude + extra, ""
            expected = "Test262:AsyncTestComplete" if asynchronous(source) else "ok"
            for strict in modes(source):
                path = Path(directory) / name
                program = test_source(source, strict, node=node, harness=harness + extra,
                                      done=scripts.get(DONE), fresh=fresh)
                path.write_text(prelude + program, encoding="utf-8")
                r = subprocess.run([engine, *flags, str(path)], capture_output=True, text=True, timeout=20)
                if r.returncode < 0:
                    raise ValueError(f"{engine} received signal {-r.returncode} in {name}")
                result = r.stdout.strip()
                if error := global_exception(source):
                    result = exception_result(r.returncode, r.stdout, r.stderr, error)
                elif r.returncode:
                    result = f"exit {r.returncode}: " + (r.stderr or r.stdout)[-600:].strip()
                count += 1
                if result != expected:
                    failed[name, result or "missing completion marker"].append("strict" if strict else "sloppy")
    failures = sum(map(len, failed.values()))
    label = LABELS[folder]
    files = len(tests) - len(unsupported) - len(fixtures)
    print(f"{engine} Test262 {label}: {count - failures}/{count} runs passed across {files} files", flush=True)
    for name, (n, feature) in unsupported.items():
        print(f"  UNSUPPORTED {name}: {n} runs require {feature}", flush=True)
    for (name, message), variants in failed.items():
        print(f"  FAIL {name} ({', '.join(variants)}): {message}", flush=True)
    return failures + sum(n for n, _ in unsupported.values())


def run_tests(engine, root, folders=(LOGICAL, SIMPLE)):
    groups = [(folder, *inputs(root, folder)) for folder in folders]
    return sum(run_group(engine, *group) for group in groups)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help=f"Test262 checkout at {REVISION}")
    parser.add_argument("--engine", default="node", help="script shell (default node)")
    parser.add_argument("--group", required=True, choices=GROUPS)
    parser.add_argument("--annex-b", action="store_true", help="include tests requiring createIsHTMLDDA")
    args = parser.parse_args()
    core, web = GROUPS[args.group], ANNEX_GROUPS.get(args.group)
    if args.annex_b and not web:
        parser.error("no Annex B tests for this group")
    try:
        TARGET.mkdir(parents=True, exist_ok=True)
        if run_tests(args.engine, args.root, (*core, *web) if args.annex_b else core):
            sys.exit("Test262 failures or unsupported runs above.")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
