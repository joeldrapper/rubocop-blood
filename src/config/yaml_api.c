/* libyaml's api.c with the version its own build would define. A string macro
 * can't be given in the package's c_flags, so all four are here. */
#define YAML_VERSION_MAJOR 0
#define YAML_VERSION_MINOR 2
#define YAML_VERSION_PATCH 5
#define YAML_VERSION_STRING "0.2.5"
#include "../../vendor/libyaml/src/api.c"
