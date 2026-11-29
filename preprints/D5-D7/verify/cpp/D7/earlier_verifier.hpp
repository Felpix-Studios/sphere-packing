// Identity of the Python verifier that earlier versions of this package shipped as
// verify/D7/verify_d7_bonferroni.py. The file is no longer part of the package. It wrote the shipped
// receipt data/D7/receipt-2026-11-27.json and the six heavy component records in
// data/D7/heavy-components-2026-11-27, and those files carry this digest in "verifier_sha256".
// The quick and fast tiers accept it only through the flags named below. Every other receipt and
// component record must carry the SHA-256 of the fresh verifier source manifest.
//   verify_d7 --accept-shipped-records      --resume may reuse records stamped with this digest
//   endpoint_d7 --receipt-from-earlier-verifier   the receipt must carry this digest
//   endpoint_d7 --seeded-from-earlier-verifier    the six seeded records must carry this digest
#pragma once
#include <map>
#include <string>
namespace d7 {
inline const std::map<std::string, std::string> shipped_components = {
    {"T_0_11_11_11.json", "772dd37c53e029a52f7286fab6862d4cfe407ebcaba2cc067201916e27dc69b8"},
    {"T_0_2_10_11.json", "dfc52abd879f1badb6d85e9250271df34964566a70b5d16a3a466879569748e0"},
    {"T_0_2_9_11.json", "aa50351f957f8b07b75e20bef88efeb6391ef78f52bac94499393af6a80f6f78"},
    {"T_0_3_11_11.json", "7efb569654f606a40531f9f5ab96d1a62e94352304cd37597e566c7d3e2872f0"},
    {"T_1_10_11_11.json", "339f974085437d8c8f4cfc8e597b09b85d5700c4f14aa92f3d75011fbd71d940"},
    {"T_1_11_11_11.json", "ae4201ede7792b26ab09df412b70374828ca089e7037fff2ceaa8ceede551336"}
};
constexpr const char* EARLIER_VERIFIER_PATH = "verify/D7/verify_d7_bonferroni.py";
constexpr const char* EARLIER_VERIFIER_SHA256 = "b3300575cfdc121988dd839f19ad8c8293bcbee53ea7da1c7e6d2604161d1c28";
}  // namespace d7
